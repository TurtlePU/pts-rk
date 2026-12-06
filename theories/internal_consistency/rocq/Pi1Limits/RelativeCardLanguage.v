(** First-order descriptions with object parameters. Every description compiles
    to one literal H formula and one assignment, including under quantifiers. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets
 RelativeCardPairs RelativeCardIdentity RelativeCardMaps.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation valuation := (hs_valuation M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation J := (RelativeR.J B).
Definition address := (nat+X)%type.
Definition eval (v:valuation)(i:address):X := match i with inl n=>v n|inr c=>c end.
Definition coded (P:valuation->Prop) := exists p (s:nat->address),formula_wf TH p=true /\
 forall v,reads (fun i=>eval v(s i)) p <-> P v.
Lemma atom_code p s (wf:formula_wf TH p=true):coded (fun v=>reads (fun i=>eval v(s i)) p).
Proof. exists p,s;split;[exact wf|reflexivity]. Qed.
Definition merge {A:Type}(s t:nat->A) i := if Nat.even i then s (Nat.div2 i) else t (Nat.div2 i).
Lemma halves n:Nat.even(2*n)=true /\ Nat.div2(2*n)=n /\
 Nat.even(S(2*n))=false /\ Nat.div2(S(2*n))=n.
Proof. induction n as [|n h];[repeat split;reflexivity|]. replace (2*S n) with (S(S(2*n))) by lia.
 change (Nat.even(2*n)=true /\ S(Nat.div2(2*n))=S n /\ Nat.even(S(2*n))=false /\ S(Nat.div2(S(2*n)))=S n). destruct h as [h [k [l m]]]. now rewrite h,k,l,m. Qed.
Definition left_slot i:=2*i.
Definition right_slot i:=S(2*i).
Lemma left_at {A:Type} s t i:@merge A s t(left_slot i)=s i.
Proof. unfold merge,left_slot;destruct(halves i)as [a [b _]];now rewrite a,b. Qed.
Lemma right_at {A:Type} s t i:@merge A s t(right_slot i)=t i.
Proof. unfold merge,right_slot;destruct(halves i)as [_ [_ [a b]]];now rewrite a,b. Qed.
Lemma combined p q (s t:nat->address) v:
 (reads (fun i=>eval v(merge s t i)) (ren left_slot p) <-> reads (fun i=>eval v(s i))p) /\
 (reads (fun i=>eval v(merge s t i)) (ren right_slot q) <-> reads (fun i=>eval v(t i))q).
Proof. split;rewrite RelativeCardSets.renamed;apply RelativeRecovery.interpret_ext;intro i;[rewrite left_at|rewrite right_at];reflexivity. Qed.
Lemma both P Q (cp:coded P)(cq:coded Q):coded (fun v=>P v /\ Q v).
Proof. destruct cp as [p [s [wf hp]]],cq as [q [t [wq hq]]].
 exists (And (ren left_slot p)(ren right_slot q)),(merge s t). split.
 - cbn [And formula_wf];now rewrite !formula_wf_ren,wf,wq.
 - intro v;destruct(combined p q s t v)as [a b];now rewrite RelativeHLogic.conjunction,a,b,hp,hq.
Qed.
Lemma either P Q (cp:coded P)(cq:coded Q):coded (fun v=>J(P v \/ Q v)).
Proof. destruct cp as [p [s [wf hp]]],cq as [q [t [wq hq]]].
 exists (Or (ren left_slot p)(ren right_slot q)),(merge s t). split.
 - cbn [Or formula_wf];now rewrite !formula_wf_ren,wf,wq.
 - intro v;destruct(combined p q s t v)as [a b];rewrite RelativeHLogic.alternative.
   apply RelativeR.congr. now rewrite a,b,hp,hq.
Qed.
Lemma implies P Q (cp:coded P)(cq:coded Q):coded (fun v=>P v -> Q v).
Proof. destruct cp as [p [s [wf hp]]],cq as [q [t [wq hq]]].
 exists (Imp (ren left_slot p)(ren right_slot q)),(merge s t). split.
 - cbn [formula_wf];now rewrite !formula_wf_ren,wf,wq.
 - intro v;destruct(combined p q s t v)as [a b]. cbn [RelativeRecovery.interpret]. now rewrite a,b,hp,hq.
Qed.
Definition pop (i:address):address:=match i with inl n=>inl (Nat.pred n)|inr x=>inr x end.
Definition push (s:nat->address) i:=match s i with inl 0=>0|_=>S i end.
Lemma binder p s v x : reads (hs_extend M x (fun i=>eval v(pop(s i))))(ren(push s)p) <->
 reads(fun i=>eval (hs_extend M x v)(s i))p.
Proof. rewrite RelativeCardSets.renamed. apply RelativeRecovery.interpret_ext. intro i. unfold push.
 destruct(s i)as [[|k]|c] eqn:h;cbn [hs_extend];try rewrite h;reflexivity. Qed.
Lemma some P (cp:coded P):coded(fun v=>J(exists x,P(hs_extend M x v))).
Proof. destruct cp as [p [s [wf hp]]]. exists (Ex(ren(push s)p)),(fun i=>pop(s i)). split.
 - cbn [Ex formula_wf];now rewrite formula_wf_ren.
 - intro v;rewrite RelativeHLogic.existential. apply RelativeR.congr;split;intros [x value];exists x;
   [apply hp,(proj1(binder p s v x)),value|apply (proj2(binder p s v x)),hp,value].
Qed.
Lemma all P (cp:coded P):coded(fun v=>forall x,P(hs_extend M x v)).
Proof. destruct cp as [p [s [wf hp]]]. exists (All(ren(push s)p)),(fun i=>pop(s i)). split.
 - cbn [formula_wf];now rewrite formula_wf_ren.
 - intro v;split;intros f x;[apply hp,(proj1(binder p s v x)),f|apply (proj2(binder p s v x)),hp,f].
Qed.
Lemma two P (cp:coded(fun v=>P(v 0)(v 1))):RelativeCardMaps.definable B M P.
Proof. destruct cp as [p [s [wf hp]]].
 pose (select:=fun i=>match s i with inl n=>match n with 0=>0|1=>1|_=>2+i end|inr _=>2+i end).
 pose (rho:=fun i=>eval (fun _=>hs_default M)(s i)).
 exists (ren select p),rho;split;[now rewrite formula_wf_ren|].
 intros x y. unfold RelativeCardMaps.relation. rewrite RelativeCardSets.renamed.
 transitivity(reads(fun i=>eval(hs_extend M x (hs_extend M y(fun _=>hs_default M)))(s i))p).
 - apply RelativeRecovery.interpret_ext;intro i;unfold select,rho;destruct(s i)as [[|[|n]]|c] eqn:h;cbn [Nat.add hs_extend];try rewrite h;reflexivity.
 - apply hp.
Qed.
Lemma at_relation P (def:RelativeCardMaps.definable B M P) (x y:address):
 coded(fun v=>P(eval v x)(eval v y)).
Proof. destruct def as [p [rho [wf h]]].
 exists p,(fun i=>match i with 0=>x|1=>y|S(S n)=>inr(rho n)end). split;[exact wf|].
 intro v;rewrite <-h. apply RelativeRecovery.interpret_ext;intros [|[|i]];reflexivity.
Qed.
Lemma at_pair (x y z:address):coded(fun v=>RelativeCardPairs.opair B M(eval v x)(eval v y)(eval v z)).
Proof. exists (h_opair_formula (Var 0)(Var 1)(Var 2)),(fun i=>match i with 0=>x|1=>y|_=>z end).
 split;[reflexivity|intro v;apply RelativeCardPairs.ordered_read]. Qed.
Lemma at_mem (x y:address):coded(fun v=>RelativeHLogic.member B M(eval v x)(eval v y)).
Proof. exists (mem (Var 0)(Var 1)),(fun i=>match i with 0=>x|_=>y end);split;reflexivity. Qed.
Lemma at_eq (x y:address):coded(fun v=>RelativeHLogic.eqv B M(eval v x)(eval v y)).
Proof. exists (Eq (Var 0)(Var 1)),(fun i=>match i with 0=>x|_=>y end);split;reflexivity. Qed.
End Objects.
Print Assumptions two.
