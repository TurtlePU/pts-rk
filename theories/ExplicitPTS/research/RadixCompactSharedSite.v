From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector ClosedTarget CompactMachine CompactScope CompactRecords RAMLayout RAMPlacement RAMFileLayout RAMDeclarations FieldChecks FileBindings RecordRequests RecordContents.
From PTSrk.ExplicitPTS.research Require RadixCompactDomainRun RadixCompactPoolSites RadixPoolHeadFacts RadixRAMRequestRows RadixRAMRankPlan.
Import ListNotations.
Set Implicit Arguments.
Definition body w xs lib q opt:=match opt with
 |None=>is_pi xs q=false
 |Some d=>exists t,is_pi xs q=true /\number d=child xs q 0 /\RadixRAMRequestRows.sized w d /\length d=w /\In(false,number d)(RadixPoolSites.file_at lib 0) /\placed xs(number d)(raw_node t) /\closed 0(ordinary(contents_at xs)(number d))end.
Theorem lookup w rs lib count id:let xs:=map RadixBackendIndexed.decoded rs in let q:=statement_address xs 0(number count)(number id)in
 xs=emit 0(library_node lib)[]->scoped_file lib=true->number count=CompactScope.entries lib->number id<number count->length rs<2^w->exists t,placed xs q(raw_node t) /\body w xs lib q(RadixCompactDomainRun.domain w q t).
Proof. intros xs q Original Scope C N Cap;assert(File:placed xs 0(library_node lib))by(rewrite Original;now exists []).
 destruct(@RadixCompactPoolSites.statement xs lib 0(number count)(number id)File Scope ltac:(lia)ltac:(lia))as[t[Placed Fields]];change(placed xs q(raw_node t))in Placed;change(RadixCompactPoolSites.in_decl xs(RadixPoolSites.file_at lib 0)q t)in Fields;exists t;split;[exact Placed|];pose proof(ordinary_pi _ _ _ Placed)as Pi;
 destruct t as[| | |[| |]a b];cbn[RadixCompactDomainRun.domain body]in *;try exact Pi;
 destruct Fields as[Site[_ Closed]];pose proof(located_child _ _ _ 0(raw_node a)Placed eq_refl)as P;destruct(@RadixPoolHeadFacts.children xs q a b Placed)as[Start End];rewrite Start in Site,P;
 assert(Bound:S q<2^w)by(pose proof(@RadixRAMRankPlan.within rs(S q)(raw_node a)P);lia);exists a;rewrite digits_number by exact Bound;rewrite digits_length,Start;
 rewrite(proj1(contents_laws xs)_ _ P);repeat split;try assumption;try lia;unfold RadixRAMRequestRows.sized;rewrite digits_length;auto with arith. Qed.
Print Assumptions lookup.
