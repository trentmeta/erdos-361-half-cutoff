#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t; using Q=uint64_t;
struct Bits {
    array<Q,4> w{};
    void set(int i){w[i/64]|=Q(1)<<(i%64);}
    Bits add(int x)const{
        Bits b=*this;
        int a=x/64,r=x%64;
        for(int i=0;i+a<4;++i){
            b.w[i]|=w[i+a]>>r;
            if(r && i+a+1<4)b.w[i]|=w[i+a+1]<<(64-r);
        }
        return b;
    }
    U low()const{return U(w[0])|(U(w[1])<<64);}
};
int count(U a){return __builtin_popcountll(Q(a))+__builtin_popcountll(Q(a>>64));}
int first(U a){return Q(a)?__builtin_ctzll(Q(a)):64+__builtin_ctzll(Q(a>>64));}
int first_alt(U a){
    U e=a & ((U(0x5555555555555555ULL)<<64) | 0x5555555555555555ULL);
    int l=first(a);
    return (l&1) && e && first(e)==l+1 ? l+1:l;
}
uint64_t nodes,budget; bool alt; struct Budget{};
vector<int> path;
bool dfs(Bits gaps,U pool,int need) {
    if(++nodes>budget)throw Budget{};
    if(!need)return true;
    if(need==1 && pool){path.push_back(first(pool));return true;}
    while(count(pool)>=need){
        int x=alt?first_alt(pool):first(pool);
        pool &= ~(U(1)<<x);
        Bits b=gaps.add(x);
        path.push_back(x);
        if(dfs(b,pool&~b.low(),need-1))return true;
        path.pop_back();
    }
    return false;
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    int lo=stoi(argv[1]),hi=stoi(argv[2]);alt=stoi(argv[3]);budget=stoull(argv[4]);
    if(lo<4||hi>250||lo>hi||lo%2||hi%2||!budget)return 2;
    cout<<"n,threshold,status,nodes,witness\n";
    for(int n=lo;n<=hi;n+=2){
        nodes=0;path.clear(); Bits a;a.set(n);
        int goal=(n+5)/6+2;
        U pool=(U(1)<<(n/2+1))-2;
        string status;
        try {status=dfs(a,pool,goal)?"COUNTEREXAMPLE":"NO";}
        catch(Budget&){status="BUDGET";path.clear();}
        if(status=="COUNTEREXAMPLE"){
            vector<bool> seen(n+1,false);seen[0]=true;
            if(path.size()!=static_cast<unsigned>(goal)) return 3;
            for(int a:path)for(int s=n;s>=a;--s)seen[s]=seen[s]||seen[s-a];
            if(seen[n])return 3;
        }
        cout<<n<<','<<goal<<','<<status<<','<<nodes<<',';
        for(unsigned k=0;k<path.size();++k)cout<<(k?" ":"")<<path[k];
        cout<<endl;
    }
}
