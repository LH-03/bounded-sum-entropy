// Three independent senders. The first two put half their mass in each of
// {0,1} and {r-1,r}; the third may use the whole alphabet, or omit r.
// Floating point proposes log weights. Only dyadic inequalities certify a box.
// The local leaf near the origin is proved analytically in the accompanying MD.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
using I=std::int64_t;
using U=std::uint64_t;
#ifndef MICRO_SHORT
#define MICRO_SHORT 0
#endif
#ifndef MICRO_SPAN
#define MICRO_SPAN 13
#endif
#if defined(_MSC_VER) && !defined(__clang__)
#include <__msvc_int128.hpp>
using Wide=std::_Signed128;
#else
using Wide=__int128;
#endif
constexpr bool short_case=MICRO_SHORT!=0;
constexpr int L=4, r=MICRO_SPAN, N=3*r+1-int(short_case), D=1<<23;
static_assert(r>=3 && r<=13);
constexpr I H=I(1)<<40;
constexpr U P=U(1)<<48;
using Log=std::array<I,N>;
using Point=std::array<int,4>;
struct Box{Point lo{},hi{};};
struct Row{std::array<int,16> at{};std::array<double,16> weight{};int n=0;double b=0;};
std::array<bool,N> variable;
std::array<U,40> powers;
U budget;
constexpr double ln2=.6931471805599453094;
int phase(int s){return s%r;}
I bulk(int s){return (s/r)==1?H/2:-H/2;}
U ceildiv(Wide x,U y){return U(x/y)+(x%y!=0);}
U upper_power(I score){
    // All callers first check -26 <= score/H <= 5.
    int whole=int(score/H);I frac=score%H;
    if(frac<0){frac+=H;--whole;}
    U v=P;
    for(int j=0;j<40;++j)if(frac&(H>>(j+1)))v=ceildiv(Wide(v)*powers[j],P);
    return whole<0?ceildiv(v,U(1)<<-whole):v<<whole;
}
void init(){
    U u=2*P;
    for(auto& k:powers){
        Wide z=Wide(u)*P;U a=U(std::sqrt(double(u)*double(P)));
        while(Wide(a)*a<z)++a;
        while(a>0&&Wide(a-1)*(a-1)>=z)--a;
        k=u=a;
    }
    for(int s=0;s<N;++s)variable[s]=std::min(phase(s),r-phase(s))<=L;
    // Strict rational lower bounds for sqrt(8) and 8/3^(3/4).
    const U b2=U(Wide(282842712474618ULL)*P/100000000000000ULL);
    const U b3=U(Wide(350953070120663ULL)*P/100000000000000ULL);
    budget=(short_case?b2:b3)+std::min(2*L,r-1)*b2;
}
const std::array<int,4> where={0,1,r-1,r};
using Kernel=std::array<I,2*r+1>;
Kernel kernel(const Point& q){
    std::array<I,4>a={D-q[0],q[0],q[1],D-q[1]};
    std::array<I,4>b={D-q[2],q[2],q[3],D-q[3]};
    Kernel v{};
    for(int i=0;i<4;++i)for(int j=0;j<4;++j)v[where[i]+where[j]]+=a[i]*b[j];
    return v;
}
Point vertex(const Box& b,int mask){
    Point p;for(int j=0;j<4;++j)p[j]=(mask>>j&1)?b.hi[j]:b.lo[j];return p;
}
bool exact(const Box& b,const Log& g){
    U sum=0;for(int s=0;s<N;++s)if(variable[s]){
        if(g[s]<-26*H||g[s]>5*H)return false;
        sum+=upper_power(g[s]);
    }
    if(sum>=budget)return false;
    for(int h=0;h<16;++h){
        auto v=kernel(vertex(b,h));
        for(int j=0;j<=r-int(short_case);++j){
            Wide value=0;I affected=0;
            for(int k=0;k<=2*r;++k)if(v[k]){
                int s=j+k;value+=Wide(v[k])*(variable[s]?g[s]:bulk(s));
                if(variable[s])affected+=v[k];
            }
            if(value<0 || (affected&&value==0))return false;
        }
    }
    return true;
}
void add_rows(std::vector<Row>& out,const Point& q){
    auto v=kernel(q);
    for(int j=0;j<=r-int(short_case);++j){
        Row a;I inside=0,twice_out=0;
        for(int k=0;k<=2*r;++k)if(v[k]){
            int s=j+k;
            if(variable[s]){a.at[a.n]=s;a.weight[a.n++]=double(v[k]);inside+=v[k];}
            else twice_out+=v[k]*(bulk(s)>0?1:-1);
        }
        if(!inside)continue;
        for(int i=0;i<a.n;++i)a.weight[i]/=inside;
        a.b=(-.5*ln2)*double(twice_out)/inside;out.push_back(a);
    }
}
using Real=std::array<double,N>;
double dot(const Real& g,const Row& a){
    double f=0;for(int i=0;i<a.n;++i)f+=a.weight[i]*g[a.at[i]];return f;
}
void update(const Row& a,double& lam,Real& y){
    // Coordinate ascent in the dual of min sum(exp(g)). Fixed lower floors
    // keep logs finite. No bound from this heuristic is used for acceptance.
    std::array<double,16> base{};
    for(int i=0;i<a.n;++i)base[i]=std::max(0.,y[a.at[i]]-lam*a.weight[i]);
    auto f=[&](double x,double& der){
        double h=-a.b;der=0;
        for(int i=0;i<a.n;++i){
            double w=a.weight[i],v=std::max(1e-8,base[i]+x*w);
            h+=w*std::log(v);der+=w*w/v;
        }
        return h;
    };
    double l=0,h=32,x=std::clamp(lam,1e-7,30.),der;
    if(f(0,der)>=0)x=0;
    else for(int step=0;step<12;++step){
        double g=f(x,der);if(std::abs(g)<1e-8)break;
        if(g<0)l=x;else h=x;
        const double v=x-g/der;x=(v>l&&v<h)?v:(l+h)/2;
    }
    lam=x;for(int i=0;i<a.n;++i)y[a.at[i]]=base[i]+x*a.weight[i];
}
bool propose(const Box& b,Log& trial,int effort){
    std::vector<Row> rows;
    for(int h=0;h<16;++h)add_rows(rows,vertex(b,h));
    Point mid;for(int j=0;j<4;++j)mid[j]=(b.lo[j]+b.hi[j])/2;
    const size_t corners=rows.size();add_rows(rows,mid);
    std::vector<size_t> active;std::vector<double> lambda(rows.size(),0);
    std::vector<bool> used(rows.size(),false);
    for(size_t j=corners;j<rows.size();++j){active.push_back(j);used[j]=true;}
    Real y{},g{};double cap=double(budget)/P;
    for(int iter=0;iter<effort;++iter){
        for(auto j:active)update(rows[j],lambda[j],y);
        double mass=0;
        for(int s=0;s<N;++s)if(variable[s]){
            double z=std::max(y[s],1e-7);g[s]=std::log(z);mass+=z;
        }
        size_t worst=0;double loss=-1e30;
        for(size_t j=0;j<corners;++j){
            double d=rows[j].b-dot(g,rows[j]);
            if(d>loss){loss=d;worst=j;}
        }
        if(mass*std::exp(loss+1.2e-11)<cap){
            double lift=std::log(cap/mass);
            bool valid=true;
            for(int s=0;s<N;++s)if(variable[s]){
                double bits=(g[s]+(loss+lift)/2)/ln2;
                if(!std::isfinite(bits)||bits<-26||bits>5){valid=false;break;}
                trial[s]=I(std::floor(bits*H));
            }
            if(!valid)continue;
            if(exact(b,trial))return true;
        }
        double lower=mass;
        for(auto j:active)lower+=lambda[j]*(rows[j].b-dot(g,rows[j]));
        if(iter>2&&lower>cap+.00001)return false;
        if(!used[worst]){used[worst]=true;active.push_back(worst);}
    }
    return false;
}
struct Stat{U cells=0,cert=0,local=0,order=0,splits=0;int depth=0;} stats;
U cap_nodes=100000000;int effort=26;
void cover(const Box& b,int depth){
    if(++stats.cells>cap_nodes)throw std::runtime_error("node budget");
    stats.depth=std::max(depth,stats.depth);
    if(stats.cells%100000==0){std::printf("cells=%llu depth=%d\n",(unsigned long long)stats.cells,depth);std::fflush(stdout);}
    // Exchange senders, then use common reflection so the largest conditional
    // shift probability is the low-side shift of the first sender.
    if(b.hi[0]<std::max({b.lo[1],b.lo[2],b.lo[3]})){++stats.order;return;}
    int sum=0;for(int x:b.hi)sum+=x;
    if(sum<=D/512){++stats.local;return;} // total defect probability <=1/1024
    Log trial{};
    if(propose(b,trial,effort)){++stats.cert;return;}
    int i=0;for(int j=1;j<4;++j)if(b.hi[j]-b.lo[j]>b.hi[i]-b.lo[i])i=j;
    int mid=(b.lo[i]+b.hi[i])/2;
    if(mid<=b.lo[i]){
        std::fprintf(stderr,"unresolved [%d,%d,%d,%d] to [%d,%d,%d,%d]\n",
           b.lo[0],b.lo[1],b.lo[2],b.lo[3],b.hi[0],b.hi[1],b.hi[2],b.hi[3]);
        if(propose(b,trial,300)){++stats.cert;return;}
        throw std::runtime_error("dyadic grid exhausted");
    }
    ++stats.splits;Box l=b,h=b;l.hi[i]=mid;h.lo[i]=mid;cover(l,depth+1);cover(h,depth+1);
}
int main(int argc,char**argv){
    try{
        if(argc>1)cap_nodes=std::strtoull(argv[1],nullptr,10);
        if(argc>2)effort=std::atoi(argv[2]);
        init();Box b{};b.hi.fill(D);cover(b,0);
        if(stats.cells!=2*stats.splits+1 || stats.cert+stats.local+stats.order!=stats.splits+1)
            throw std::runtime_error("tree incomplete");
        std::printf("PASS cells=%llu splits=%llu cert=%llu local=%llu order=%llu depth=%d\n",
           (unsigned long long)stats.cells,(unsigned long long)stats.splits,(unsigned long long)stats.cert,
           (unsigned long long)stats.local,(unsigned long long)stats.order,stats.depth);
    }catch(const std::exception& e){std::fprintf(stderr,"INCOMPLETE %s\n",e.what());return 1;}
}
