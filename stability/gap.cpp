#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;using Q=uint64_t;
struct Bits {
    array<Q,4> w{};
    void set(int i){ w[i/64]|=Q(1)<<(i%64); }
    bool has(int i)const {return (w[i/64]>>(i%64))&1;}
    Q right_word(int q,int r)const{
        if(q>=4)return 0;
        return (w[q]>>r)|((r && q+1<4)?w[q+1]<<(64-r):0);
    }
    U shift_low(int x)const{
        int q=x/64,r=x%64;
        return U(right_word(q,r))|(U(right_word(q+1,r))<<64);
    }
    Bits add(int x)const{
        Bits z=*this;
        for(int i=0;i<4;++i) z.w[i]|=right_word(i+x/64,x%64);
        return z;
    }
    bool range(int low,int high)const {
        for(int a=(low/64);a<=high/64;++a){
            int l=max(0,low-64*a), h=min(63,high-64*a);
            Q x=w[a]&(~Q(0)<<l)&(~Q(0)>>(63-h));
            if(x)return true;
        }
        return false;
    }
};
int cnt(U x){return __builtin_popcountll(Q(x))+__builtin_popcountll(Q(x>>64));}
int lsb(U x){return Q(x)?__builtin_ctzll(Q(x)):64+__builtin_ctzll(Q(x>>64));}
int msb(U x){return Q(x>>64)?127-__builtin_clzll(Q(x>>64)):63-__builtin_clzll(Q(x));}
U b(int x){return U(1)<<x;}
uint64_t nodes,budget,intervals,colors,peels;
int target,mode;U low_set;bool use_theorem;
struct Budget{};
vector<int> picked;
bool forbidden_interval(const Bits& g,int lo,int hi,int need){
    for(int j=2;j<=min(6,need);++j){
        int a=max(1,j*(hi-need)+j*(j+1)/2), z=min(target,hi+(j-1)*lo+(j-1)*(j-2)/2);
        if(a<=z && g.range(a,z)) return true;
    }
    return false;
}
int cover(U left,const Bits& g,int cap){
    int groups=0;
    while(left && groups<cap){
        ++groups;U next=left;
        while(next){
            int x=msb(next);left&=~b(x);
            next &= left & g.shift_low(x);
        }
    }
    return groups;
}
bool dfs(U pool,const Bits& g,int need,int lowneed){
    if(++nodes>budget)throw Budget{};
    if(!need)return true;
    for(;;){
        const int c=cnt(pool);
        if(c<need||cnt(pool&low_set)<lowneed)return false;
        if(c==need){
            Bits all=g;
            for(U p=pool;p;p&=p-1){
                int x=lsb(p);
                if(all.has(x))return false;
                all=all.add(x);
            }
            for(U p=pool;p;p&=p-1)picked.push_back(lsb(p));
            return true;
        }
        if(need==1){picked.push_back(lsb(lowneed?(pool&low_set):pool));return true;}
        int a=lsb(pool),z=msb(pool);
        if((mode&1)&&forbidden_interval(g,a,z,need)){++intervals;return false;}
        int x=a;
        if((mode&2)&&c <= need+15){
            int max_conf=-1;
            U keep=pool;
            for(U p=pool;p;p&=p-1){
                const int i=lsb(p);
                const int d=cnt(pool & ~b(i) & g.shift_low(i));
                if(c-1-d<need-1) keep&=~b(i);
                if(d>max_conf){x=i;max_conf=d;}
            }
            if(keep!=pool){pool=keep;++peels;continue;}
            if(cover(pool,g,need)<need){++colors;return false;}
            if(lowneed>1 && cover(pool&low_set,g,lowneed)<lowneed){++colors;return false;}
        }
        U cell=b(x);pool&=~cell;
        auto after=g.add(x);
        picked.push_back(x);
        if(dfs(pool&~after.shift_low(0),after,need-1,max(0,lowneed-int(bool(cell&low_set)))))return true;
        picked.pop_back();
        // Tail iteration is the exhaustive exclude branch.
    }
}
int main(int argc,char**argv){
    if(argc!=6){cerr<<"usage: tighten first_even last_even mode[0..3] budget use-quarter[0/1]\n";return 2;}
    int lo=stoi(argv[1]),hi=stoi(argv[2]);mode=stoi(argv[3]);budget=stoull(argv[4]); use_theorem=stoi(argv[5]);
    if(lo<4||hi>250||hi%2||lo%2||hi<lo||mode<0||mode>3||!budget||(use_theorem&&lo<32))return 2;
    cout<<"n,target_size,status,nodes,interval_prunes,cover_prunes,peel_rounds\n";
    for(target=lo;target<=hi;target+=2){
        int m=target/2,a=target/3,H=m-a+1,k=H+1;
        Bits g;g.set(target);U pool=b(m+1)-2;low_set=b(a)-2;
        nodes=intervals=colors=peels=0;picked.clear();string status;
        try{status=dfs(pool,g,k,use_theorem?((H+3)/4+1):0)?"COUNTEREXAMPLE":"NO";}
        catch(Budget&){status="BUDGET";picked.clear();}
        if(status=="COUNTEREXAMPLE"){
            vector<bool> dp(target+1);dp[0]=true;
            if(picked.size()!=static_cast<unsigned>(k))return 3;
            sort(picked.begin(),picked.end());
            if(adjacent_find(picked.begin(),picked.end())!=picked.end())return 3;
            for(int x:picked)for(int s=target;s>=x;--s)dp[s]=dp[s]||dp[s-x];
            if(dp[target])return 3;
        }
        cout<<target<<','<<k<<','<<status<<','<<nodes<<','<<intervals<<','<<colors<<','<<peels<<endl;
    }
}
