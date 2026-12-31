// Independent seed checker: odd-only sieve and DIF/DIT transforms over a second prime.
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <cassert>
#include <iostream>
#include <fstream>
#include <chrono>
#include <algorithm>
using namespace std;using u32=uint32_t;using u64=uint64_t;using i64=int64_t;
constexpr u32 Q=1811939329, root=13; // Q-1=27*2^26
u32 expmod(u32 a,u64 k){u32 ans=1;while(k){if(k&1)ans=(u64)ans*a%Q;a=(u64)a*a%Q;k>>=1;}return ans;}
u32 add(u32 a,u32 b){u32 c=a+b;return c>=Q?c-Q:c;}
u32 sub(u32 a,u32 b){return a>=b?a-b:a+Q-b;}
void fwd(vector<u32>&a){for(size_t span=a.size();span>1;span>>=1){size_t h=span>>1;u32 z=expmod(root,(Q-1)/span);for(size_t base=0;base<a.size();base+=span){u32 w=1;for(size_t j=0;j<h;j++){u32 u=a[base+j],v=a[base+j+h];a[base+j]=add(u,v);a[base+j+h]=(u64)sub(u,v)*w%Q;w=(u64)w*z%Q;}}}}
void inv(vector<u32>&a){for(size_t span=2;span<=a.size();span<<=1){size_t h=span>>1;u32 z=expmod(root,(Q-1)-(Q-1)/span);for(size_t base=0;base<a.size();base+=span){u32 w=1;for(size_t j=0;j<h;j++){u32 u=a[base+j],v=(u64)a[base+j+h]*w%Q;a[base+j]=add(u,v);a[base+j+h]=sub(u,v);w=(u64)w*z%Q;}}}u32 scale=expmod(a.size(),Q-2);for(u32&v:a)v=(u64)v*scale%Q;}
i64 ceildiv(i64 a,i64 b){return (a+b-1)/b;}
int main(int argc,char**argv){
 assert(argc==3);i64 X=stoll(argv[1]);assert(X>=100000&&X<=300000000);
 for(u32 d=2;u64(d)*d<=Q;d++)assert(Q%d);
 assert(expmod(root,(Q-1)/2)!=1&&expmod(root,(Q-1)/3)!=1);
 auto t=chrono::steady_clock::now();
 const i64 lim=X*199/100;vector<bool> bad(lim/2+1,false);bad[0]=true;
 for(i64 p=3;p*p<=lim;p+=2)if(!bad[p/2])for(i64 j=p*p;j<=lim;j+=2*p)bad[j/2]=true;
 auto prime=[&](i64 p){return p==2||(p>2&&p<=lim&&(p&1)&&!bad[p/2]);};
 // Independent encoding: directly exponentiate positions 2a2 and a3 after splitting sum parity.
 // R=2a2+a3; parity a3. For e, index (R-e)/2.
 i64 a_min=ceildiv(X-1,6),a_max=(X*169/100-1)/6;
 i64 b_min=ceildiv(ceildiv(X*170,100)-1,12),b_max=(lim-1)/12;
 i64 U=ceildiv(X*49,100),V=X*71/100;size_t len=1;
 while(len<size_t(a_max-a_min+1+(b_max-b_min)/2))len<<=1;
 assert((Q-1)%len==0&&a_max-a_min+1<Q);
 vector<u32>A(len),B(len),ans(V-U+1);
 for(i64 a=a_min;a<=a_max;a++)A[a-a_min]=prime(6*a+1);
 fwd(A);
 for(int e=0;e<2;e++){
  fill(B.begin(),B.end(),0);i64 b0=b_min;if((b0&1)!=e)b0++;
  for(i64 b=b0;b<=b_max;b+=2)B[(b-b0)/2]=prime(12*b+1);
  fwd(B);for(size_t k=0;k<len;k++)B[k]=(u64)B[k]*A[k]%Q;inv(B);
  for(i64 R=U;R<=V;R++)if((R&1)==e){i64 k=(R-b0)/2-a_min;assert(0<=k&&k<i64(len));ans[R-U]=B[k];}
 }
 ifstream f(argv[2],ios::binary);assert(f.good());u32 mn=Q;i64 arg=U;
 for(i64 R=U;R<=V;R++){
  unsigned char b[4];assert(f.read((char*)b,4));u32 x=u32(b[0])|u32(b[1])<<8|u32(b[2])<<16|u32(b[3])<<24;
  if(ans[R-U]!=x){cerr<<"MISMATCH R="<<R<<" independently="<<ans[R-U]<<" supplied="<<x<<endl;return 1;}
  if(x<mn){mn=x;arg=R;}
 }
 assert(f.peek()==EOF);
 cout<<"ALT_PASS X="<<X<<" Q="<<Q<<" NTT="<<len<<" rows="<<ans.size()<<" min="<<mn<<" argmin="<<arg<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
