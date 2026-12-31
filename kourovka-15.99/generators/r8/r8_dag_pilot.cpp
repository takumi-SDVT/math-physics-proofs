// Arithmetic-only witness DAG pilot for the R8 forest recurrence.
// A node is (operation, previous node, side node); all edges go backward.
// Each value witness is a node with first coordinate equal to the value.
// High weights 5,15 and products of values may not be reused as pair nodes.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <fstream>
using namespace std;
using U=uint64_t;
using I=uint32_t;
struct Node { I a,b,x,y; uint8_t op; };
int main(int argc,char**argv) {
 U N=argc>1?stoull(argv[1]):88013, cap=2*N, K=12;
 if(N<1||N>1621131)return 2;
 vector<Node> ns{{1,1,0,0,0}};
 vector<I> ids((cap+1)*K), witness(N+1,UINT32_MAX);
 vector<uint8_t> used(cap+1);
 auto mk=[&](I a,I b,I x,I y,uint8_t op){I id=ns.size();ns.push_back({a,b,x,y,op});return id;};
 vector<I> sides{0};set<pair<I,I>> seen{{1,1}};
 for(size_t j=0;j<sides.size();j++)for(I w:{1,2}) {
  I id=sides[j]; Node z=ns[id]; I a=(w-1)*z.a+z.b,b=(2*w-1)*z.a+z.b;
  if(b<=24&&seen.insert({a,b}).second)sides.push_back(mk(a,b,id,0,w));
 }
 auto add=[&](U a,U b,I x,I y,uint8_t op){
  if(a<1||a>N||b>cap)return;
  auto off=b*K;I n=used[b];
  for(I i=0;i<n;i++)if(ns[ids[off+i]].a==a)return;
  if(n>=K && witness[a]!=UINT32_MAX)return;
  I id=mk(a,b,x,y,op);
  if(witness[a]==UINT32_MAX)witness[a]=id;
  if(n<K){ids[off+n]=id;used[b]++;}
 };
 witness[1]=0; used[1]=1;ids[K]=0;
 for(U b=1;b<=cap;b++)for(I i=0;i<used[b];i++){
  I id=ids[b*K+i];U a=ns[id].a;
  for(I w:{5,15}){U v=(w-1)*a+b;if(v<=N&&witness[v]==UINT32_MAX)witness[v]=mk(v,0,id,0,w);}
  for(I w:{1,2})add((w-1)*a+b,(2*w-1)*a+b,id,0,w);
  for(size_t j=1;j<sides.size();j++){I s=sides[j];add(a*ns[s].a,b*ns[s].b,id,s,3);}
 }
 // explicit low special witness
 if(N>=25097&&witness[25097]==UINT32_MAX){
  I a=sides[1],b=0;
  for(I s:sides)if(ns[s].a==2&&ns[s].b==3)b=s;
  if(!b||ns[a].a!=1||ns[a].b!=2)return 3;
  I id=0;
  for(I op:{1,3,3,1,4,4,2,1,2,3,1}){
   Node z=ns[id]; if(op>=3){I s=op==3?a:b;id=mk(z.a*ns[s].a,z.b*ns[s].b,id,s,3);}
   else id=mk((op-1)*z.a+z.b,(2*op-1)*z.a+z.b,id,0,op);
  }
  if(14*ns[id].a+ns[id].b!=25097)return 4;
  witness[25097]=mk(25097,0,id,0,15);
 }
 for(U a=2;a<=N;a++)if(witness[a]!=UINT32_MAX)
  for(U b=2;b<=N/a;b++)if(witness[b]!=UINT32_MAX&&witness[a*b]==UINT32_MAX)
   witness[a*b]=mk(a*b,0,witness[a],witness[b],4);
 // repair only missing values
 vector<I> tail{0};seen={{1,1}};
 for(size_t i=0;i<tail.size();i++)for(I w:{1,2}){
  I id=tail[i];Node z=ns[id];I a=(w-1)*z.a+z.b,b=(2*w-1)*z.a+z.b;
  if(b<=256&&seen.insert({a,b}).second)tail.push_back(mk(a,b,id,0,w));
 }
 sort(tail.begin(),tail.end(),[&](I a,I b){return pair{ns[a].b,ns[a].a}<pair{ns[b].b,ns[b].a};});
 I repairs=0;
 for(U v=1;v<=N;v++)if(witness[v]==UINT32_MAX){
  bool done=false;
  for(I s:tail){if(done)break;U f=ns[s].a,g=ns[s].b;
   for(I w:{2,5,15}){if(done)break;U den=(w-1)*f;
    for(U b=1;b<=min(cap,(v-1)/g);b++){
     U num=v-b*g;if(num%den)continue;U a=num/den;if(a<1||a>N)continue;
     for(I j=0;j<used[b];j++){I id=ids[b*K+j];if(ns[id].a!=a)continue;
      I z=mk(a*f,b*g,id,s,3);witness[v]=mk(v,w==2?3*a*f+b*g:0,z,0,w);done=true;repairs++;break;}
     if(done)break;
    }
   }
  }
 }
 // Compact backwards reachable sub-DAG. Validate each exact arithmetic row.
 vector<I> ren(ns.size(),0); vector<uint8_t> mark(ns.size(),0);
 for(U v=1;v<=N;v++)if(witness[v]==UINT32_MAX){cerr<<"MISSING "<<v<<"\n";return 5;}else mark[witness[v]]=1;
 for(size_t i=ns.size();i-->0;)if(mark[i]){Node z=ns[i];if(z.op){if(z.x>=i)return 6;mark[z.x]=1;if(z.op==3||z.op==4){if(z.y>=i)return 6;mark[z.y]=1;}}}
 I num=0;for(size_t i=0;i<ns.size();i++)if(mark[i])ren[i]=num++;
 U pairCount=0,termCount=0,productCount=0;
 ofstream out("r8-pilot.tsv");out<<"R8-DAG-v1 "<<N<<" "<<num<<"\n";
 for(size_t i=0;i<ns.size();i++)if(mark[i]){
  Node z=ns[i];Node x=ns[z.x],y=ns[z.y];bool ok=false;
  switch(z.op){case 0:ok=i==0&&z.a==1&&z.b==1;break;
  case 1:case 2:ok=x.b&&z.a==(z.op-1)*U(x.a)+x.b&&z.b==(2*z.op-1)*U(x.a)+x.b;break;
  case 3:ok=x.b&&y.b&&z.a==U(x.a)*y.a&&z.b==U(x.b)*y.b;break;
  case 4:ok=!z.b&&z.a==U(x.a)*y.a;break;
  case 5:case 15:ok=x.b&&!z.b&&z.a==(z.op-1)*U(x.a)+x.b;break;}
  if(!ok)return 7;if(z.op==4)productCount++;else if(z.b)pairCount++;else termCount++;
  out<<I(z.op)<<" "<<ren[z.x]<<" "<<ren[z.y]<<" "<<z.a<<" "<<z.b<<"\n";
 }
 out<<"WITNESSES\n";for(U v=1;v<=N;v++){if(ns[witness[v]].a!=v)return 8;out<<ren[witness[v]]<<"\n";}
 out.close();
 cout<<"PASS N "<<N<<" raw "<<ns.size()<<" reached "<<num<<" pair "<<pairCount<<" terminal "<<termCount<<" product "<<productCount<<" repairs "<<repairs<<"\n";
}
