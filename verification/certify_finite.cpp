// Exhaustive Shannon-entropy certificate for three or four finite-alphabet summands.
// C++17. No external libraries. Integer arithmetic decides every proof step.
// Example: c++ -std=c++17 -O3 certify_finite.cpp -o certify_finite
// ADDER_SENDERS is the number of summands; ADDER_SPAN is their maximum value.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>

#ifndef ADDER_SPAN
#define ADDER_SPAN 3
#endif
#ifndef ADDER_SENDERS
#define ADDER_SENDERS 4
#endif
constexpr int users=ADDER_SENDERS, r=ADDER_SPAN, letters=r+1;
static_assert(users==3 || users==4);
constexpr int pairs=(users-1)*r+1, outputs=users*r+1;
constexpr int power(int base, int exponent) {
    return exponent ? base*power(base,exponent-1) : 1;
}
static_assert(r>=2 && r<=8, "Arithmetic limits assume 2 <= span <= 8");
using U32 = std::uint32_t;
using U64 = std::uint64_t;
using I64 = std::int64_t;
constexpr U64 D=U64(1)<<(users==3?16:14);
constexpr U64 pair_scale=users==3?D*D:D*D*D, output_scale=pair_scale*D;
constexpr I64 L = I64(1)<<24;
constexpr U64 P = U64(1)<<24;

struct Bounds { I64 lo,hi; };
constexpr int coarse = 4096, mantissa_bits = 24;
constexpr U64 mantissa_one = U64(1)<<mantissa_bits;
std::array<Bounds,coarse+1> table;
U64 ceil_div(U64 a,U64 b) { return a/b+(a%b!=0); }

void make_log_table() {
    // log(1+i/4096) = 2*atanh(i/(8192+i)). The omitted tail after
    // power 31 is at most 2*(1/3)^33/(33*(1-1/9)) < 1/L.
    for (int i=0;i<=coarse;++i) {
        U64 den=2*coarse+i, zl=U64(L)*i/den, zh=ceil_div(U64(L)*i,den);
        U64 sl=zl*zl/L, sh=ceil_div(zh*zh,L), tl=zl, th=zh, low=0, high=0;
        for (int j=1;j<=31;j+=2) {
            low+=tl/j; high+=ceil_div(th,j);
            tl=tl*sl/L; th=ceil_div(th*sh,L);
        }
        table[i]={I64(2*low),I64(2*high+1)};
    }
}
Bounds log_mantissa(U64 y) {
    // y is in [2^24,2^25]. For y/base=1+x, x/(1+x) <= log(1+x) <= x.
    int i=int(y>>(mantissa_bits-12))-coarse;
    U64 base=U64(coarse+i)<<(mantissa_bits-12), rem=y-base;
    return {table[i].lo+I64(U64(L)*rem/y), table[i].hi+I64(ceil_div(U64(L)*rem,base))};
}
Bounds log_integer(U64 x) {
    if(x==0 || x>output_scale) throw std::runtime_error("log argument out of range");
    int e=0;
    for(U64 n=x;n>1;n>>=1) ++e;
    U64 a,b;
    if(e<=mantissa_bits) a=b=x<<(mantissa_bits-e);
    else {
        U64 stride=U64(1)<<(e-mantissa_bits);
        a=x/stride; b=ceil_div(x,stride);
    }
    return {e*table[coarse].lo+log_mantissa(a).lo,
            e*table[coarse].hi+log_mantissa(b).hi};
}

using Input = std::array<U32,letters>;
using Pair = std::array<U64,pairs>;
using Exact = std::array<U64,outputs>;
using Real = std::array<double,outputs>;
using Costs = std::array<I64,outputs>;
struct Simplex { int size=letters; std::array<Input,letters> v{}; };
using Cell = std::array<Simplex,users>;
constexpr int max_rows = power(letters,users);
struct Work {
    std::array<Pair,power(letters,users-1)> other[users];
    int n_other[users],n_rows;
    std::array<Real,max_rows> vertex;
    std::array<std::array<U32,outputs>,max_rows> upper_mass;
    Exact lo,hi;
} w;
Real guide;
Costs guide_cost;
I64 achievable;

void set_reference() {
    // All but one sender are fair endpoint coins. The last sender's rational
    // weights give a feasible entropy lower bound at either sender count.
    Exact weight{};
    for(int s=0;s<letters;++s) {
        U64 a=(s==0 || s==r)?(users==3?6204:5821):10000;
        if constexpr(users==3) {
            weight[s]+=a; weight[r+s]+=2*a; weight[2*r+s]+=a;
        } else {
            weight[s]+=a; weight[r+s]+=3*a; weight[2*r+s]+=3*a; weight[3*r+s]+=a;
        }
    }
    U64 total=0; for(auto v:weight) total+=v;
    Bounds z=log_integer(total); I64 lower=0;
    for(int s=0;s<outputs;++s) {
        Bounds x=log_integer(weight[s]);
        guide[s]=double(weight[s])/double(total);
        guide_cost[s]=z.hi-x.lo;
        lower+=I64(weight[s])*(z.lo-x.hi);
    }
    achievable=lower/I64(total);
}
Pair convolution(const Input& a,const Input& b) {
    Pair p{};
    for(int i=0;i<letters;++i) for(int j=0;j<letters;++j) p[i+j]+=U64(a[i])*b[j];
    return p;
}
void fill_others(const Cell& cell,int i) {
    const auto& a=cell[(i+1)%users];
    const auto& b=cell[(i+2)%users];
    int count=0;
    for(int u=0;u<a.size;++u) for(int v=0;v<b.size;++v) {
        Pair p=convolution(a.v[u],b.v[v]);
        if constexpr(users==3) w.other[i][count++]=p;
        else {
            const auto& c=cell[(i+3)%users];
            for(int k=0;k<c.size;++k) {
                Pair z{};
                for(int m=0;m<=2*r;++m) for(int j=0;j<letters;++j)
                    z[m+j]+=p[m]*c.v[k][j];
                w.other[i][count++]=z;
            }
        }
    }
    w.n_other[i]=count;
}
void vertices(const Cell& cell) {
    fill_others(cell,0);
    w.lo.fill(output_scale); w.hi.fill(0); w.n_rows=0;
    for(int i=0;i<cell[0].size;++i) for(int j=0;j<w.n_other[0];++j) {
        Exact p{};
        for(int u=0;u<letters;++u) for(int v=0;v<pairs;++v)
            p[u+v]+=U64(cell[0].v[i][u])*w.other[0][j][v];
        for(int s=0;s<outputs;++s) {
            w.lo[s]=std::min(w.lo[s],p[s]); w.hi[s]=std::max(w.hi[s],p[s]);
            w.vertex[w.n_rows][s]=double(p[s])/double(output_scale);
            w.upper_mass[w.n_rows][s]=U32(ceil_div(p[s],output_scale/P));
        }
        ++w.n_rows;
    }
}
bool entropy_cut(const Costs& cost) {
    // -log of the trial probability is nonnegative. Rounded-up masses
    // and rounded-up log costs give an upper bound for every vertex.
    for(int h=0;h<w.n_rows;++h) {
        I64 upper=0;
        for(int k=0;k<outputs;++k) upper+=I64(w.upper_mass[h][k])*cost[k];
        if(upper>=I64(P)*achievable) return false;
    }
    return true;
}
Costs rational_cost(const Real& proposed) {
    constexpr int grid=1<<22;
    std::array<U32,outputs> counts{}; U64 total=0;
    for(int k=0;k<outputs;++k) {
        if(!std::isfinite(proposed[k])) throw std::runtime_error("nonfinite trial proposal");
        counts[k]=std::max(1,int(std::clamp(proposed[k],0.,1.)*grid+.5));
        total+=counts[k];
    }
    Costs cost; I64 z=log_integer(total).hi;
    for(int k=0;k<outputs;++k) cost[k]=z-log_integer(counts[k]).lo;
    return cost;
}
bool find_entropy_cut() {
    if(entropy_cut(guide_cost)) return true;
    // The following floating point iterations propose rational references.
    // Their decisions never certify a cell without the integer test above.
    Real q{};
    for(int h=0;h<w.n_rows;++h) for(int k=0;k<outputs;++k) q[k]+=w.vertex[h][k];
    for(double& v:q) v=.999*v/w.n_rows+.001/outputs;
    double target=double(achievable)/L;
    for(int it=0;it<8;++it) {
        Real cost; double entropy=0;
        for(int k=0;k<outputs;++k) {cost[k]=-std::log(q[k]); entropy+=q[k]*cost[k];}
        int best=0; double cap=-1;
        for(int h=0;h<w.n_rows;++h) {
            double g=0; for(int k=0;k<outputs;++k) g+=w.vertex[h][k]*cost[k];
            if(g>cap) {cap=g;best=h;}
        }
        if(cap<=target+.00002 && entropy_cut(rational_cost(q))) return true;
        if(entropy>target+.001 || cap-entropy<.00005 || it==7) break;
        const Real& p=w.vertex[best]; double curvature=0;
        for(int k=0;k<outputs;++k) {double z=p[k]-q[k];curvature+=z*z/q[k];}
        double step=std::clamp((cap-entropy)/std::max(curvature,1e-20),.001,.75);
        for(int k=0;k<outputs;++k) q[k]+=step*(p[k]-q[k]);
    }
    return false;
}
// For three summands on {0,...,5}, any input that reaches the conjectured
// value must satisfy sum_i(E U_i-1/2)^2 + W < 29/1000 (U_i=X_i/5).
// W/2 bounds E min(U_i U_j,(1-U_i)(1-U_j)) from above for each pair.
// All lower bounds below use the common squared denominator (r*D)^2.
bool incompatible_moments(const Cell& cell) {
    constexpr I64 unit=I64(r)*D;
    constexpr I64 cutoff=29*unit*unit/1000;
    I64 mean_loss=0;
    std::array<I64,3> distance{};
    for(int i=0;i<3;++i) {
        I64 low_mean=unit,high_mean=0,low_distance=unit;
        for(int v=0;v<cell[i].size;++v) {
            I64 mean=0,near_endpoint=0;
            for(int j=0;j<=r;++j) {
                mean+=I64(j)*cell[i].v[v][j];
                near_endpoint+=I64(std::min(j,r-j))*cell[i].v[v][j];
            }
            low_mean=std::min(low_mean,mean);
            high_mean=std::max(high_mean,mean);
            low_distance=std::min(low_distance,near_endpoint);
        }
        I64 gap=std::max<I64>({0,low_mean-unit/2,unit/2-high_mean});
        mean_loss+=gap*gap;
        distance[i]=low_distance;
    }
    I64 largest_pair=std::max({distance[0]*distance[1],distance[1]*distance[2],
                               distance[0]*distance[2]});
    if(mean_loss+2*largest_pair>cutoff) return true;
    for(int i=0;i<3;++i) {
        const Simplex& first=cell[i];
        const Simplex& second=cell[(i+1)%3];
        std::array<I64,letters> costs{};
        for(int y=1;y<r;++y) {
            I64 low=unit*r;
            for(int v=0;v<first.size;++v) {
                I64 value=0;
                for(int x=1;x<r;++x)
                    value+=I64(std::min(x*y,(r-x)*(r-y)))*first.v[v][x];
                low=std::min(low,value);
            }
            costs[y]=low;
        }
        I64 low=unit*unit;
        for(int v=0;v<second.size;++v) {
            I64 value=0;
            for(int y=1;y<r;++y) value+=costs[y]*second.v[v][y];
            low=std::min(low,value);
        }
        if(mean_loss+2*low>cutoff) return true;
    }
    return false;
}

enum class Kind { order, face, entropy, moments, restrict_symbol, split };
struct Rule { Kind kind; int sender=0,symbol=0; };
Rule classify(const Cell& cell) {
    U32 prev=0; int face_count=0;
    for(const Simplex& a:cell) {
        U32 lo=U32(D),hi=0;
        for(int v=0;v<a.size;++v) {
            U32 t=U32(D)-a.v[v][0]-a.v[v][r];
            lo=std::min(lo,t); hi=std::max(hi,t);
        }
        if(hi==0 && ++face_count==users-2) return {Kind::face};
        if(hi<prev) return {Kind::order};
        prev=std::max(lo,prev);
    }
    if constexpr(users==3 && r==5) {
        if(incompatible_moments(cell)) return {Kind::moments};
    }
    vertices(cell);
    if(find_entropy_cut()) return {Kind::entropy};
    // The derivative test is used only when every output mass is positive
    // throughout this cell. The common output denominator cancels in log ratios.
    for(auto a:w.lo) if(a==0) return {Kind::split};
    Costs lo,hi;
    for(int k=0;k<outputs;++k) {lo[k]=log_integer(w.lo[k]).lo; hi[k]=log_integer(w.hi[k]).hi;}
    for(int i=0;i<users;++i) {
      if(i) fill_others(cell,i);
      for(int j=0;j<letters;++j) {
        bool used=false;
        for(int k=0;k<cell[i].size;++k) used|=(cell[i].v[k][j]>0);
        if(!used) continue;
        for(int k=0;k<letters;++k) if(k!=j) {
            bool strict=true;
            for(int h=0;h<w.n_other[i] && strict;++h) {
                I64 lower=0;
                for(int s=0;s<pairs;++s) {
                    I64 cost=lo[s+j]-hi[s+k];
                    U64 mass=w.other[i][h][s];
                    if constexpr(users==4) {
                        // Use a lower bound on this signed term at scale P.
                        constexpr U64 stride=pair_scale/P;
                        mass=(cost>=0)?mass/stride:ceil_div(mass,stride);
                    }
                    lower+=I64(mass)*cost;
                }
                strict=(lower>0);
            }
            if(strict) return {Kind::restrict_symbol,i,j};
        }
      }
    }
    return {Kind::split};
}

struct Stats { U64 nodes=0,order=0,face=0,entropy=0,moments=0,empty=0,restricted=0,splits=0; int depth=0; } stats;
U64 node_limit=~U64(0);
void cover(Cell cell,int depth) {
    if(++stats.nodes>node_limit) throw std::runtime_error("node budget reached; incomplete");
    stats.depth=std::max(stats.depth,depth);
    if(stats.nodes%2000000==0) {std::printf("visited %llu cells\n",(unsigned long long)stats.nodes);std::fflush(stdout);}
    while(true) {
        Rule d=classify(cell);
        if(d.kind==Kind::face) {++stats.face; return;}
        if(d.kind==Kind::order) {++stats.order; return;}
        if(d.kind==Kind::entropy) {++stats.entropy; return;}
        if(d.kind==Kind::moments) {++stats.moments; return;}
        if(d.kind==Kind::split) break;
        Simplex& simplex=cell[d.sender]; int left=0;
        for(int i=0;i<simplex.size;++i) if(simplex.v[i][d.symbol]==0)
            simplex.v[left++]=simplex.v[i];
        ++stats.restricted;
        if(left==0) {++stats.empty;return;}
        if(left==simplex.size) throw std::runtime_error("invalid restriction");
        simplex.size=left;
    }
    int sender=-1,a=-1,b=-1; I64 widest=0;
    for(int i=0;i<users;++i) for(int j=0;j<cell[i].size;++j)
        for(int k=j+1;k<cell[i].size;++k) {
            I64 len=0;
            for(int s=0;s<letters;++s) {I64 diff=I64(cell[i].v[j][s])-cell[i].v[k][s];len+=diff*diff;}
            if constexpr(users==3 && r==5) {
                I64 mean_change=0,interior_change=0;
                for(int s=0;s<=r;++s) {
                    I64 difference=I64(cell[i].v[j][s])-cell[i].v[k][s];
                    mean_change+=s*difference;
                    if(s>0 && s<r) interior_change+=difference;
                }
                len=r*r*len+6*mean_change*mean_change+6*r*r*interior_change*interior_change;
            }
            if(len>widest) {widest=len;sender=i;a=j;b=k;}
        }
    if(sender<0 || depth>=160) throw std::runtime_error("unresolved cell");
    Input midpoint;
    for(int s=0;s<letters;++s) {
        U32 sum=cell[sender].v[a][s]+cell[sender].v[b][s];
        if(sum%2) throw std::runtime_error("dyadic mesh exhausted");
        midpoint[s]=sum/2;
    }
    ++stats.splits;
    Cell second=cell; cell[sender].v[b]=midpoint; second[sender].v[a]=midpoint;
    cover(cell,depth+1); cover(second,depth+1);
}
int main(int argc,char** argv) {
    try {
        if(argc>1) node_limit=std::strtoull(argv[1],nullptr,10);
        make_log_table(); set_reference();
        Cell full{};
        for(auto& a:full) for(int j=0;j<letters;++j) a.v[j][j]=U32(D);
        // By reflection one may take Pr(X_1=0)>=Pr(X_1=r).
        full[0].v[r][0]=U32(D/2); full[0].v[r][r]=U32(D/2);
        cover(full,0);
        if(stats.nodes!=2*stats.splits+1 ||
           stats.order+stats.face+stats.entropy+stats.moments+stats.empty!=stats.splits+1)
            throw std::runtime_error("tree accounting failed");
        std::printf("PASS n=%d r=%d lower=%lld/%lld nodes=%llu depth=%d splits=%llu "
                    "leaves[order=%llu face=%llu entropy=%llu moments=%llu empty=%llu] restrictions=%llu\n",
                    users,r,(long long)achievable,(long long)L,(unsigned long long)stats.nodes,stats.depth,
                    (unsigned long long)stats.splits,(unsigned long long)stats.order,
                    (unsigned long long)stats.face,(unsigned long long)stats.entropy,(unsigned long long)stats.moments,
                    (unsigned long long)stats.empty,(unsigned long long)stats.restricted);
    } catch(const std::exception& e) {std::fprintf(stderr,"INCOMPLETE: %s\n",e.what());return 1;}
}
