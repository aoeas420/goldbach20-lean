// Exact transition-by-transition validation. Arithmetic primality is used only
// by the expected-result checker; no oracle or macro replaces a machine step.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <optional>
#include <string>
#include <unordered_set>
#include <vector>
struct Action{int write,dir,state;};
struct Config{std::unordered_set<long long> ones;long long head=0;int state=0;};
struct Canon{long long p,q,origin;bool right;};
const std::string names="ABCDEFGHIJKLMNOPQRSU";
const std::array<std::array<std::string,2>,20> texttable={{
 {"1LJ","0RF"},{"0RJ","1LU"},{"1RP","1LC"},{"0LE","1RG"},
 {"1LQ","1LE"},{"1LQ","1RF"},{"0RH","0LB"},{"0LM","1RO"},
 {"1RB","0LI"},{"1RJ","0RK"},{"1RL","1RK"},{"0LM","0LS"},
 {"1LN","1LM"},{"1LE","0LC"},{"---","1RD"},{"1RO","1RP"},
 {"0RA","0LR"},{"0RH","1LR"},{"1LI","1LS"},{"0RB","0LU"}}};
std::array<std::array<Action,2>,20> table;
void init(){for(int s=0;s<20;s++)for(int b=0;b<2;b++){
 auto a=texttable[s][b];table[s][b]=a=="---"?Action{0,0,-1}:Action{a[0]-'0',a[1]=='R'?1:-1,(int)names.find(a[2])};}}
bool step(Config&c){auto a=table[c.state][c.ones.contains(c.head)];if(a.state<0)return false;
 if(a.write)c.ones.insert(c.head);else c.ones.erase(c.head);c.head+=a.dir;c.state=a.state;return true;}
bool prime(long long n){if(n<2)return false;for(long long d=2;d*d<=n;d++)if(n%d==0)return false;return true;}
std::optional<Canon> decode(const Config&c){
 if(c.state!=7||!c.ones.contains(c.head))return{};
 std::vector<long long> cells(c.ones.begin(),c.ones.end());std::sort(cells.begin(),cells.end());
 std::vector<std::array<long long,2>> runs;
 for(auto x:cells){if(!runs.empty()&&runs.back()[1]+1==x)runs.back()[1]=x;else runs.push_back({x,x});}
 if(runs.size()!=2||runs[1][0]-runs[0][1]!=2)return{};
 if(c.head!=runs[0][0]&&c.head!=runs[1][0])return{};
 return Canon{runs[0][1]-runs[0][0],runs[1][1]-runs[1][0],runs[0][0],c.head==runs[1][0]};
}
Config input(long long p,long long q,bool right){Config c;c.state=7;c.head=right?p+2:0;
 for(long long x=0;x<=p;x++)c.ones.insert(x);for(long long x=p+2;x<=p+q+2;x++)c.ones.insert(x);return c;}
bool equal(Canon a,Canon b){return a.p==b.p&&a.q==b.q&&a.origin==b.origin&&a.right==b.right;}
Canon expect(Canon a){
 if(!a.right&&prime(a.p)){a.right=true;return a;}
 if(a.right&&prime(a.q)){a.p=a.p+a.q+2;a.q=0;a.right=false;return a;}
 a.p--;a.q++;a.right=false;return a;
}
void print(Canon c){std::cout<<"{\"p\":"<<c.p<<",\"q\":"<<c.q<<",\"right\":"<<(c.right?"true":"false")<<",\"origin\":"<<c.origin<<"}";}
int main(int argc,char**argv){
 init();std::string mode=argc>1?argv[1]:"blank";long long bound=argc>2?std::stoll(argv[2]):200;
 uint64_t cap=argc>3?std::stoull(argv[3]):1000000000ULL;
 if(mode=="blank"){
  Config c;std::optional<Canon> previous;uint64_t last=0,entries=0;long long stage=2;
  for(uint64_t k=0;k<=cap;k++){
   if(auto d=decode(c)){
    entries++;
    if(!previous){if(d->p!=4||d->q!=0||d->right||d->origin!=-3){std::cerr<<"BAD BOOT\n";return 1;}}
    else if(!equal(*d,expect(*previous))){std::cerr<<"BAD MACRO at step "<<k<<"\n";return 2;}
    if(!d->right&&d->q==0){
     if(d->p!=stage+2){std::cerr<<"BAD STAGE\n";return 3;}stage=d->p;
     std::cout<<"{\"stage\":"<<stage<<",\"steps\":"<<k<<",\"entries\":"<<entries;
     if(previous){std::cout<<",\"witness\":";print(*previous);}
     std::cout<<"}\n";std::cout.flush();
     if(stage>=bound){std::cerr<<"PASS blank through stage="<<stage<<" steps="<<k<<" entries="<<entries<<"\n";return 0;}
    }
    previous=d;last=k;
   }
   if(!step(c)){std::cerr<<"UNEXPECTED HALT step="<<k<<" last_entry="<<last<<"\n";return 4;}
  }
  std::cerr<<"STEP LIMIT\n";return 5;
 }
 if(mode=="grid"){
  uint64_t cases=0,total=0,maxsteps=0;
  for(long long p=0;p<=bound;p++)for(long long q=0;q<=bound;q++)for(bool right:{false,true}){
   if(right&&(p<2||q<1))continue;
   auto c=input(p,q,right);Canon start{p,q,0,right};bool done=false;
   for(uint64_t k=0;k<=cap;k++){
    if(k)if(auto d=decode(c)){
     if((!right&&p==0)||!equal(*d,expect(start))){std::cerr<<"WRONG GRID p="<<p<<" q="<<q<<" right="<<right<<" steps="<<k<<"\n";return 6;}
     total+=k;maxsteps=std::max(maxsteps,k);done=true;break;
    }
    if(!step(c)){
     if(right||p!=0||c.state!=14||c.ones.contains(c.head)){std::cerr<<"WRONG GRID HALT p="<<p<<" q="<<q<<" right="<<right<<"\n";return 7;}
     total+=k;maxsteps=std::max(maxsteps,k);done=true;break;
    }
   }
   if(!done){std::cerr<<"GRID LIMIT p="<<p<<" q="<<q<<" right="<<right<<"\n";return 8;}cases++;
  }
  std::cout<<"{\"scope\":\"Finite exact-step grid diagnostics\",\"bound\":"<<bound
   <<",\"cases\":"<<cases<<",\"total_steps\":"<<total<<",\"max_steps\":"<<maxsteps<<"}\n";return 0;
 }
 return 9;
}
