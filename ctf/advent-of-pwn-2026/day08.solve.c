/*
 * Krampus's Labyrinth (Advent of Pwn 2026, Day 08) - offline solver.
 *
 * The maze is a deterministic finite-state machine on a 16-bit room number,
 * and every door press is one call to FUN_00160ec0, a pure static binary-fuse
 * filter lookup baked into /challenge/krampus. oracle() below is a faithful C
 * port of that function, used as an oracle: a breadth-first search over all
 * 65536 room states finds the shortest door sequence from the start room to
 * the exit (the door whose low-16 return code is 4).
 *
 * The caller in the binary uses only the LOW 16 BITS of the return (movzx ax):
 *   code16 == 0         advance (room_state already updated)
 *   code16 in {1,2,3}   key-found / frosted-door event (still a real move)
 *   code16 == 4         WIN (the exit)
 *   code16 > 4          abort() (off the map, no edge)
 *
 * Inputs, produced once from a live process as described in section 5 of the
 * writeup (break at the first isatty, recover the PIE base from the stack
 * return address, then use gdb's `dump binary memory`):
 *   s288.bin  the 0x48-byte filter descriptor at offset 0x80288 in the binary
 *   t288.bin  the 10894 x 16-byte table the descriptor points at
 * Both live in RELRO and are identical for every player, so they are not
 * included here; regenerate them from the challenge binary.
 *
 * Build and run:
 *   cc -O2 -o solve day08.solve.c && ./solve s288.bin t288.bin
 * Prints the win state, the move count, and the door string to replay, e.g.
 *   DOORS=2431224113113114243241
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static uint8_t S[0x48];
static uint8_t *TAB;
static uint64_t NENT;

static inline uint32_t U32(int o){ uint32_t v; memcpy(&v,S+o,4); return v; }
static inline int32_t  I32(int o){ int32_t v;  memcpy(&v,S+o,4); return v; }
static inline uint64_t U64(int o){ uint64_t v; memcpy(&v,S+o,8); return v; }
static inline uint16_t U16(int o){ uint16_t v; memcpy(&v,S+o,2); return v; }

// returns raw 32-bit result; *aborted=1 on abort() paths; writes *st if filter wrote a state.
static unsigned oracle(int param_2, uint16_t *st, int *wrote, int *aborted){
  *wrote = 0; *aborted = 0;
  uint32_t uVar1 = U32(0x2c);
  if (uVar1 == 0xfffffffe) { *aborted=1; return 0; }
  uint64_t c2 = U64(0x10), c3 = U64(0x18), c4 = U64(0x20), n = U64(0x08);
  int32_t pmul = I32(0x30), padd = I32(0x34);
  uint32_t seed13 = U32(0x28); uint16_t seed12 = U16(0x38);
  char fp3a=(char)S[0x3a],fp3b=(char)S[0x3b],fp3c=(char)S[0x3c],fp3d=(char)S[0x3d],
       fp3e=(char)S[0x3e],fp3f=(char)S[0x3f],fp40=(char)S[0x40];

  uint32_t uVar8 = (~(0xffffffffu << (uVar1 & 0x1f))) & (uint32_t)(param_2 * pmul + padd);
  uint64_t uVar13 = (uint64_t)seed13;
  uint64_t uVar12 = (uint64_t)seed12;
  uint32_t uVar15 = 0xfffffffe;
  do {
    uint64_t uVar9 = uVar12 & 0xffff;
    if (n <= uVar9) { *aborted=1; return 0; }
    uint64_t uVar16 = (uVar13 & 0xffffffff) * c4;
    uVar12 = (uint64_t)(uVar9 + c2) ^ uVar16;
    uVar13 = ((uVar12 >> 0x1e) ^ uVar12) * c3;
    int iVar17 = (int)uVar9;
    uint64_t ta = *(uint64_t*)(TAB + (uint64_t)(uint32_t)(iVar17<<4));
    uVar13 = (uVar13 >> 0x1b) ^ ta ^ uVar13;
    uVar12 = uVar13 >> 0x20;
    char cVar7 = (char)uVar13;
    uint32_t uVar11 = (uint32_t)(uVar13 >> 0x10);
    uint32_t uVar14 = (uint32_t)(uVar13 >> 0x20);
    if (fp3c == cVar7) return uVar11 ^ uVar14;
    if (fp3d == cVar7) return uVar11 + uVar14;
    if (fp3e == cVar7) {
      if (st==NULL || (uVar13 & 0xffff0000)==0) { *aborted=1; return 0; }
      *st = (uint16_t)(uVar13 >> 0x10); *wrote = 1;
      uVar16 = uVar16 ^ (uint64_t)(uVar9 + c2 + 0x10000);
      uVar13 = ((uVar16 >> 0x1e) ^ uVar16) * c3;
      uint64_t tb = *(uint64_t*)(TAB + 8 + (uint64_t)(uint32_t)(iVar17<<4));
      uVar13 = (uVar13 >> 0x1b) ^ tb ^ uVar13;
    } else {
      uint8_t bVar10 = (uint8_t)(uVar13 >> 8);
      if (uVar1 <= bVar10) { *aborted=1; return 0; }
      uVar14 = uVar8 >> (bVar10 & 0x1f);
      if (fp3f == cVar7 || fp40 == cVar7) {
        uint16_t uVar6 = (uint16_t)(uVar13 >> 0x30);
        uVar11 = uVar6 & 0x1f;
        if (uVar1 <= uVar11) { *aborted=1; return 0; }
        uVar14 = uVar14 ^ (uVar8 >> (uVar11 & 0x1f));
        if (fp40 == cVar7) {
          uVar11 = (uVar6 >> 5) & 0x1f;
          if (uVar1 <= uVar11) { *aborted=1; return 0; }
          uVar14 = uVar14 ^ (uVar8 >> (uVar11 & 0x1f));
        }
        uVar14 = uVar14 & 1;
      } else {
        uVar14 = uVar14 & 1;
        if (fp3b == cVar7) uVar14 ^= 1;
        else if (fp3a != cVar7) { *aborted=1; return 0; }
      }
      uVar16 = uVar16 ^ (uint64_t)(uVar9 + c2 + 0x10000);
      uint64_t u9 = ((uVar16 >> 0x1e) ^ uVar16) * c3;
      uint64_t tb = *(uint64_t*)(TAB + 8 + (uint64_t)(uint32_t)(iVar17<<4));
      u9 = (u9 >> 0x1b) ^ tb ^ u9;
      if (uVar14 == 0) uVar12 = uVar13 >> 0x10;
      uVar12 = uVar12 & 0xffffffff;
      uVar13 = u9 >> 0x20;
      if (uVar14 == 0) uVar13 = u9;
    }
    uVar15 = uVar15 + 1;
  } while (uVar1 != uVar15);
  *aborted=1; return 0;
}

static uint8_t *readfile(const char*p, size_t*sz){
  FILE*f=fopen(p,"rb"); if(!f){perror(p);exit(1);}
  fseek(f,0,SEEK_END); long n=ftell(f); fseek(f,0,SEEK_SET);
  uint8_t*b=malloc(n); if(fread(b,1,n,f)!=(size_t)n){} fclose(f); if(sz)*sz=n; return b;
}

#ifndef START
#define START 10382
#endif

int main(int argc,char**argv){
  size_t ssz,tsz;
  uint8_t*sbuf=readfile(argc>1?argv[1]:"s288.bin",&ssz); memcpy(S,sbuf,0x48);
  TAB=readfile(argc>2?argv[2]:"t288.bin",&tsz); NENT=tsz/16;
  int start = (argc>3)?atoi(argv[3]):START;
  printf("start=%d n=%llu uVar1=%u\n", start, (unsigned long long)U64(8), U32(0x2c));
  for(int d=0; d<4; d++){ uint16_t ns=start; int w=0,ab=0;
    unsigned raw=oracle(d+start*4,&ns,&w,&ab);
    printf("  door%d raw=0x%08x code16=%u aborted=%d wrote=%d ns=%u\n",d+1,raw,raw&0xffff,ab,w,ns); }

  static int prev[65536]; static int8_t pdoor[65536]; static char vis[65536];
  for(int i=0;i<65536;i++)prev[i]=-1;
  static uint16_t q[65536+8]; int qh=0,qt=0;
  q[qt++]=start; vis[start]=1;
  int win_state=-1,win_door=-1;
  while(qh<qt){
    uint16_t s=q[qh++];
    for(int d=0; d<4; d++){
      uint16_t ns=s; int w=0,ab=0;
      unsigned raw=oracle(d+(int)s*4,&ns,&w,&ab);
      if(ab) continue;
      unsigned code16=raw&0xffff;
      if(code16==4){ win_state=s; win_door=d; goto done; }
      if(code16>4) continue;         // {5..0xFFFF}: game aborts -> no edge
      if(!w || ns==s) continue;      // code 0/1/2/3 with a real move
      if(vis[ns]) continue;
      vis[ns]=1; prev[ns]=s; pdoor[ns]=(int8_t)d; q[qt++]=ns;
    }
  }
done:
  if(win_state<0){ printf("NO WIN. visited=%d\n",qt); return 2; }
  int path[70000],plen=0,cur=win_state;
  while(cur!=-1){ path[plen++]=cur; if(cur==start)break; cur=prev[cur]; }
  char doors[70000]; int dn=0;
  for(int i=plen-1;i>0;i--) doors[dn++]=(char)('1'+pdoor[path[i-1]]);
  doors[dn++]=(char)('1'+win_door); doors[dn]=0;
  printf("WIN win_state=%d win_door=%d moves=%d\n",win_state,win_door,dn);
  printf("DOORS=%s\n",doors);
  // verify by replay
  printf("TRACE %d",start);
  { uint16_t s=start;
    for(int i=0;i<dn;i++){ uint16_t ns=s;int w=0,ab=0;
      unsigned raw=oracle((doors[i]-'1')+(int)s*4,&ns,&w,&ab); unsigned c=raw&0xffff;
      if(ab){printf(" ABORT@%d",i);break;}
      printf(" %c:c%u",doors[i],c);
      if(c==4){printf("[WIN]");break;}
      s=ns; printf("->%u",s); } }
  printf("\n");
  return 0;
}
