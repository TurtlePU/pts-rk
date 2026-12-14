From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMDeclarations RAMFileLayout RAMFrameLanes CompactScope ParallelJudgments ClosedTarget CompactMachine CompactRecords RAMPlacement RecordRequests.
From PTSrk.ExplicitPTS.research Require RadixPoolAssignment RadixPoolSites RadixArgumentLayout RadixPoolPlacement.
Import ListNotations.
Set Implicit Arguments.
Definition stmt xs n i:=statement_address xs 0 n i.
Definition cited xs n (D:RadixPoolAssignment.declarations):=forall id d b,D id=Some(d,b)->id<n /\exists A B,
 placed xs(stmt xs n id)(raw_node(ClosedTarget.node prod_tag A B))/\child xs(stmt xs n id)0=d /\child xs(stmt xs n id)1=b.
Lemma count_eq f:ParallelJudgments.entries f=CompactScope.entries f. Proof. induction f;cbn;congruence. Qed.
Lemma children xs p A B:placed xs p(raw_node(ClosedTarget.node prod_tag A B))->child xs p 0=S p /\child xs p 1=S p+RadixArgumentLayout.raw_size A.
Proof. intro P;split;[rewrite(@physical_child xs p _ 0 P)|rewrite(@physical_child xs p _ 1 P)];try reflexivity;cbn;lia. Qed.
Theorem index_sources xs f:forall p n,placed xs p(library_node f)->p+CompactScope.entries f=n->cited xs n(RadixPoolAssignment.index f p).
Proof. induction f as[|prev IH c ty];intros p n P C id a b At;[discriminate|].
 cbn[RadixPoolAssignment.index]in At;rewrite count_eq in At;destruct(id=?CompactScope.entries prev)eqn:Here.
 - apply Nat.eqb_eq in Here;subst id;destruct ty as[| | |[| |]A B];try discriminate;injection At as <- <-.
   pose proof(children_placed _ _ _ P)as Placement;cbn[library_node children_of situated]in Placement;destruct Placement as[Prior[Code[Ty _]]].
   assert(Root:stmt xs n(CompactScope.entries prev)=S p+RadixArgumentLayout.lib_size prev+RadixArgumentLayout.proof_size c).
   { unfold stmt,statement_address,proof_address,entry_address;replace(0+(n-S(CompactScope.entries prev)))with p by(cbn[CompactScope.entries]in C;lia);rewrite(located_end _ _ _ Prior),(located_end _ _ _ Code);reflexivity. }
   split;[cbn[CompactScope.entries]in C;lia|exists A,B;rewrite Root;split;[exact Ty|exact(@children xs _ A B Ty)]].
 - exact(IH (S p) n (@RadixPoolPlacement.child1 xs p _ 0 _ P eq_refl) ltac:(cbn[CompactScope.entries]in C;lia) id a b At). Qed.
Inductive source xs n p:code->nat->nat->code->Prop:=
 |Inline A B l a:source xs n p(application_code A B l a)(child xs p 1)(child xs p 3)a
 |Shared id a A B:id<n->placed xs(stmt xs n id)(raw_node(ClosedTarget.node prod_tag A B))->
 source xs n p(use_code id a)(child xs(stmt xs n id)1)(child xs p 0)a.
Definition eligible xs n (e:RadixPoolAssignment.edge):=match e with None=>True|Some((b,(r,a)),d)=>exists p id c A B,
 placed xs p(proof_node(use_code id c)) /\id<n /\placed xs(stmt xs n id)(raw_node(ClosedTarget.node prod_tag A B)) /\
 d=child xs(stmt xs n id)0 /\source xs n(child xs p 0)c b r a end.
Lemma field_exact xs n D c p b r a:cited xs n D->placed xs p(proof_node c)->RadixPoolAssignment.fields c p D=Some(b,(r,a))->source xs n p c b r a.
Proof. intros Dir Pc;destruct c;cbn [RadixPoolAssignment.fields];try discriminate.
 - intro E;injection E as <- <- <-;pose proof(@Inline xs n p A B c1 c2)as H;rewrite (@physical_child xs p _ 1 Pc),(@physical_child xs p _ 3 Pc)in H by(cbn;lia);exact H.
 - destruct(D id)as[[d y]|]eqn:At;try discriminate;intro E;injection E as <- <- <-;destruct(Dir id d y At)as[Bound[A[B[Pi[_ Body]]]]];pose proof(@Shared xs n p id c A B Bound Pi)as H;rewrite Body,(@physical_child xs p _ 0 Pc)in H by(cbn;lia);exact H. Qed.
Lemma code_rows xs n D c:forall p,cited xs n D->placed xs p(proof_node c)->Forall(eligible xs n)(RadixPoolAssignment.edges c p D).
Proof. induction c;intros p Dir At;cbn[RadixPoolAssignment.edges];try constructor;
 repeat first[apply Forall_cons;[exact I|]|apply Forall_app;split|apply IHc1;[exact Dir|]|apply IHc2;[exact Dir|]|apply IHc;[exact Dir|]];
 try solve[first[exact(@RadixPoolPlacement.child1 xs p _ 0 _ At eq_refl)|exact(@RadixPoolPlacement.child1 xs p _ 1 _ At eq_refl)|exact(@RadixPoolPlacement.child1 xs p _ 2 _ At eq_refl)|exact(@RadixPoolPlacement.child1 xs p _ 3 _ At eq_refl)]|exact I].
 destruct(RadixPoolAssignment.fields c(S p)D)as[[b[r a]]|]eqn:F,(D id)as[[d y]|]eqn:D0;try exact I.
 destruct(Dir id d y D0)as[Less[A[B[Pi[Dom Body]]]]];exists p,id,c,A,B;repeat split;try assumption;try congruence.
 assert(E:child xs p 0=S p)by(rewrite (@physical_child xs p _ 0 At);[reflexivity|cbn;lia]);rewrite E;eapply field_exact;[exact Dir|exact(@RadixPoolPlacement.child1 xs p _ 0 _ At eq_refl)|exact F]. Qed.
Theorem file_rows xs f:forall p n,placed xs p(library_node f)->p+CompactScope.entries f=n->Forall(eligible xs n)(RadixPoolAssignment.file f p).
Proof. induction f;intros p n At N;cbn [RadixPoolAssignment.file];constructor;[exact I|];rewrite Forall_app;split;
 [apply code_rows;[eapply index_sources;[exact(@RadixPoolPlacement.child1 xs p _ 0 _ At eq_refl)|cbn[CompactScope.entries]in N;lia]|exact(@RadixPoolPlacement.child1 xs p _ 1 _ At eq_refl)]|
 apply IHf;[exact(@RadixPoolPlacement.child1 xs p _ 0 _ At eq_refl)|cbn[CompactScope.entries]in N;lia]]. Qed.
Print Assumptions file_rows.
