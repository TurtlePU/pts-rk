(** A shared finite test for the three exact arithmetic graphs at one H
    level. Its input is the level, independent of the source formula. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HSetoidScopedSemantics HFullNatGraphs
 RelationalInterpretation FullNATInterpretation HFiniteMarginSemantics EAInterpretation ArithmeticSemantics.
From AppendixA Require FiniteModel FiniteCodes.
From CutTransfer Require Ground Transfer.
From FiniteArithmetic Require Atoms Quantifiers.
Module F:=FiniteModel.
Import ListNotations.
Local Open Scope nat_scope.
Unset Implicit Arguments.
Inductive op := plus | times | power.
Definition template op := match op with plus=>h_full_nat_add_template | times=>h_full_nat_mul_template
 | power=>h_full_nat_exp_template end.
Definition value op x y := match op with plus=>x+y | times=>x*y | power=>2^x end.
Definition field op i j l := match op with plus=>Rel3 0 (Var i)(Var j)(Var l)
 | times=>Rel3 1 (Var i)(Var j)(Var l) | power=>Rel2 2 (Var i)(Var l) end.
Definition args {X:Type} op (x y z:X) :=match op with power=>[x;z]|_=>[x;y;z]end.
Definition slot k i := F.box k(FiniteCodes.ordinal i).
Lemma named k i (fit:i<=k):Atoms.names k(slot k i)i.
Proof. unfold Atoms.names,slot;apply F.unbox;pose proof(FiniteCodes.ordinal_bound i);
 pose proof(FiniteCodes.tower_mono (S i)(S k)ltac:(lia));lia. Qed.

Fixpoint eval k (rho:hs_valuation(F.model k)) p : bool :=
 let tm:=fun t=>F.val k(hs_term_denote(F.model k)rho t) in
 match p with
 | Eq a b=>tm a =? tm b
 | Rel1 _ _|Rel3 _ _ _ _=>false
 | Rel2 r a b => (r=?0) && Nat.testbit(tm b)(tm a)
 | Imp a b=>if eval k rho a then eval k rho b else true
 | Not a=>negb(eval k rho a)
 | All a=>forallb(fun x=>eval k(hs_extend (F.model k)x rho)a)(F.elements k)
 end.
Lemma exact k p : forall rho,eval k rho p=true <-> hs_formula_denote(F.model k)rho p.
Proof.
 induction p;intro rho;cbn [eval hs_formula_denote].
 - rewrite Nat.eqb_eq;split;[apply F.ext|intro same;now rewrite same].
 - intuition discriminate.
 - destruct(n=?0);cbn;[reflexivity|intuition discriminate].
 - intuition discriminate.
 - rewrite <-IHp1,<-IHp2;destruct(eval k rho p1),(eval k rho p2);intuition discriminate.
 - rewrite <-IHp;destruct(eval k rho p);intuition discriminate.
 - rewrite forallb_forall;split;[intros all x;apply IHp,all,F.elements_cover|
   intros all x _;apply IHp,all].
Qed.
Definition row k o x y z := Bool.eqb
 (eval k(hs_slots (F.model k)(args o(slot k x)(slot k y)(slot k z)))(template o))
 (value o x y =? z).
Definition through k f:=forallb f(seq 0(S k)).
Definition test k := through k(fun x=>through k(fun y=>through k(fun z=>
 forallb(fun o=>row k o x y z)[plus;times;power]))).
Lemma take k f i (all:through k f=true)(fit:i<=k):f i=true.
Proof. apply(proj1(forallb_forall _ _)all),in_seq;lia. Qed.
Lemma lookup k x y z o (ok:test k=true)(hx:x<=k)(hy:y<=k)(hz:z<=k) :
 hs_template_denote (F.model k)(args o(slot k x)(slot k y)(slot k z))(template o) <-> value o x y=z.
Proof.
 pose proof(take _ _ _ (take _ _ _ (take _ _ _ ok hx) hy) hz)as ops.
 assert(inside:In o[plus;times;power])by(destruct o;cbn;auto).
 pose proof(proj1(forallb_forall _ _)ops o inside)as hit;unfold row in hit.
 unfold hs_template_denote;rewrite <-exact,(Bool.eqb_prop _ _ hit);apply Nat.eqb_eq.
Qed.
Lemma physical k m o i j l rho :
 hs_formula_denote (F.model k)rho(full_nat_translation m(field o i j l)) <->
 hs_template_denote (F.model k)(args o(rho i)(rho j)(rho l))(template o).
Proof.
 destruct o;unfold full_nat_translation,hs_template_denote;cbn [field args template translate];
 unfold instantiate3,instantiate2;rewrite hs_formula_denote_subst.
 1,2:apply hfm_h_ext_scoped with(n:=3);
  [first[exact h_full_nat_add_template_scoped|exact h_full_nat_mul_template_scoped]|
    intros [|[|[|n]]] hn;try reflexivity;lia].
 apply hfm_h_ext_scoped with(n:=2);[exact h_full_nat_exp_template_scoped|intros [|[|n]] hn;try reflexivity;lia].
Qed.
Lemma on_vars k m op i j l (ok:test k=true):Quantifiers.accurate k m(field op i j l).
Proof.
 intros v rho fit names.
 assert(slot_eq:forall n,rho n=slot k(v n))by(intro n;apply F.ext;rewrite names;apply eq_sym,named;specialize(fit n);lia).
 pose proof(lookup k (v i)(v j)(v l)op ok ltac:(specialize(fit i);lia)
   ltac:(specialize(fit j);lia)ltac:(specialize(fit l);lia))as law.
 rewrite physical,!slot_eq,law. destruct op;cbn [field value predicate_arithmetic_denote term_denote];
 try lia;change ((2^v i=v l)%nat <-> (N.of_nat 2 ^ N.of_nat(v i)=N.of_nat(v l))%N);rewrite <-Nat2N.inj_pow;lia.
Qed.
Print Assumptions lookup.
Print Assumptions on_vars.
