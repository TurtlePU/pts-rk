(** Original typing of the complete, unnormalized raw R4 family. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRPositive.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFunctionalBounded
 DirectRFunctionalAddition DirectRFunctionalMultiplication DirectRFunctionalCases DirectRFunctionalAxioms.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeBoundedRealizer GroundDegreeSplit
 GroundDegreeBoundedBranches GroundDegreeBoundedList GroundDegreeBoundedEnumeration GroundDegreeBoundedPack
 GroundDegreeBoundedFold GroundDegreeBoundedGood GroundDegreeChallenge GroundDegreeRawFamilies
 GroundDegreeBoundedRank GroundDegreeBoundedSize GroundDegreeWireSize GroundDegreeMarks.
Import ListNotations Codes DirectRKernel.Core Structural NegativeLogic FunctionalAxioms.
Import GroundDegreeBoundedList.
Unset Implicit Arguments.

Lemma actual {k}(env:nat->Term nat k)n x:
 scoped env(flat(small_atoms n x))=Bounded n(scoped env x).
Proof. rewrite scope_flat;unfold Bounded,bounded_atoms,semantic,small_atoms;rewrite map_map;reflexivity. Qed.
Lemma sort {k}(G:Ctx nat k)n x:Typed G x(lift_closed Domain)->Typed G(Bounded n x)(𝓤 8).
Proof.
 intro tx;unfold Bounded,bounded_atoms;rewrite seq_S,map_app.
 apply FunctionalBounded.flat_rank_eight;[apply Forall_map,Forall_forall;intros|];
 apply FunctionalBounded.equality_formation;[exact tx|apply lift_closed_typed,Foundations.numeral_typed|exact tx|apply lift_closed_typed,Foundations.numeral_typed].
Qed.
Definition finish_branches n:=let x:=GroundDegreeBoundedEnumeration.named 0 4 in
 bind_choices 32(small_atoms n(name 0))(cases n(name 0)(name 5)
 (fun i ei=>if i<=?n then call(name(32+i))ei else
 call(closed(no_back n))(ord_trans(threshold n)x(numerical n)ei(name 2)))10).
Lemma finite_binders n x t:
 bind_choices 32(small_atoms n x)t=collect(GroundDegreeObservation.indices(S n))n x t.
Proof.
 assert(size:length(small_atoms n x)=S n)by(unfold small_atoms,GroundDegreeObservation.indices;rewrite length_map,length_seq;reflexivity).
 unfold bind_choices,collect;rewrite size.
 assert(eq:forall i,In i(GroundDegreeObservation.indices(S n))->nth i(choices n x)bottom=nth i(small_atoms n x)bottom).
 { intros i hit;apply in_seq in hit;unfold choices;apply app_nth1;unfold small_atoms,GroundDegreeObservation.indices;rewrite length_map,length_seq;lia. }
 revert eq;generalize(GroundDegreeObservation.indices(S n));intro js;induction js;intros eq;cbn [fold_right];auto.
 rewrite(eq a(or_introl eq_refl)),IHjs;[reflexivity|intros;apply eq;now right].
Qed.
Lemma finite_type {k}(env:nat->Term nat k)n x:
 FlatOr(map(clause env n x)(GroundDegreeObservation.indices(S n)))=Bounded n(scoped env x).
Proof.
 unfold Bounded,bounded_atoms;f_equal;apply map_ext_in;intros i found;apply in_seq in found.
 unfold clause;now rewrite(proj2(Nat.leb_le i n)ltac:(lia)).
Qed.
Definition upper {k}(G:Ctx nat k)(env:nat->Term nat k)n:=Typed G(env 2)(LeAt(env 0)(lift_closed(numeral n))).
Lemma upper_move {k l}(G:Ctx nat k)(J:Ctx nat l)env eta n f:Positive.extension G J f->
 rename f(env 0)=eta 0->rename f(env 2)=eta 2->upper G env n->upper J eta n.
Proof. intros ext a b ub;pose proof(Positive.extension_typed _ _ _ _ _ ext ub)as w.
 rewrite FunctionalMultiplication.rename_order,rename_lift_closed,a,b in w;exact w. Qed.
Lemma upper_next {k}(G:Ctx nat k)env n h A:0<>h->2<>h->upper G env n->upper(G & A)(under h env)n.
Proof. intros a b w;apply(upper_move G (G & A)env(under h env)n fsucc (Positive.extension_step A(Positive.extension_refl G)));[symmetry;apply after,a|symmetry;apply after,b|exact w]. Qed.
Lemma result {k}(G:Ctx nat k)env n:data_at G env n 0 4 5->upper G env n->
 Typed G(scoped env(finish_branches n))(Bounded n(env 0)).
Proof.
 intros src ub;unfold finish_branches;rewrite finite_binders.
 change (env 0) with (scoped env (name 0));rewrite <-(finite_type env n (name 0));apply(install _ _ _ _ []);[apply low;lia|exact(proj1(proj1 src))|apply seq_NoDup| |intros i []|].
 - intros i mem;apply in_seq in mem;split;[lia|tauto].
 - intros l J eta f ext eq hs.
   pose proof(transport _ _ _ _ n 0 4 5 f ext (eq 0 ltac:(lia))(eq 4 ltac:(lia))(eq 5 ltac:(lia))src)as src'.
   pose proof(upper_move _ _ env eta n f ext(eq 0 ltac:(lia))(eq 2 ltac:(lia))ub)as ub'.
   apply application;[exact(proj1(proj1 src'))|exact(proj2 src')|].
   intros i hi A;set(theta:=under 10 eta).
   pose proof(argument J eta n(name 0)i 10(eq_sym(after eta 10 0 ltac:(lia))))as branch.
   change(Typed(J & A)(theta 10)(clause theta n(name 0)i))in branch.
   unfold clause in branch;destruct(i<=?n)eqn:finite.
   + assert(mem:In i(GroundDegreeObservation.indices(S n)++[]))by(rewrite app_nil_r;apply in_seq;apply Nat.leb_le in finite;lia).
     pose proof(hs i mem)as h;unfold clause in h;rewrite finite in h.
     pose proof(weakening RankSorts _ _ A h)as w;rewrite shift_neg,FunctionalBounded.shift_equality,<-lift_closed_shift in w.
     exact(arrow_application _ _ _ _ _ w branch).
   + pose proof(child J eta n 0 4 5 10 A ltac:(lia)ltac:(lia)ltac:(lia)src')as data.
     apply(arrow_application _ _ _ (LeAt(lift_closed(numeral(S n)))(lift_closed(numeral n))));[exact(lift_closed_typed (J & A) _ _ (order_contradiction n))|].
     exact(le_trans_at _ theta (threshold n)(GroundDegreeBoundedEnumeration.named 0 4)(numerical n)
       (name 10)(name 2)(num_known _ _ _)(proj1 data)(num_known _ _ _)branch
       (upper_next J eta n 10 A ltac:(lia)ltac:(lia)ub')).
Qed.

Definition assembled n :=receive_inv n(name 0)(body n (name 0)(name 1))(flat(small_atoms n(name 0)))4 5(finish_branches n).
Lemma assembled_typed {k}(G:Ctx nat k)env n:@wf nat RankSorts k G->
 Typed G(env 0)(lift_closed Domain)->Typed G(env 1)(GoodAt(env 0))->upper G env n->
 Typed G(scoped env(assembled n))(Bounded n(env 0)).
Proof.
 intros ctx tx tg ub;change(Bounded n(env 0))with(Bounded n(scoped env(name 0)));rewrite <-actual.
 apply(receive_typed G env n (name 0)(body n(name 0)(name 1))(flat(small_atoms n(name 0)))4 5 _).
 - apply free_name;lia.
 - exact tx.
 - exact(run G env n(name 0)(name 1)ctx tx tg).
 - rewrite actual;now apply sort.
 - intros x A B;rewrite actual;unfold shift at 1 2;rewrite !rename_bounded.
   exact(result (G & A & B)(under 5(under 4 env)) n
   (received G env n 0 4 5 ltac:(lia)ltac:(lia)ltac:(lia)tx)
   (upper_next _ _ n 5 B ltac:(lia)ltac:(lia)(upper_next _ _ n 4 A ltac:(lia)ltac:(lia)ub))).
Qed.

Theorem typed n:Typed ε(bounded_term n)(R4 n).
Proof.
 set(J:=ε & Domain);set(A:=GoodAt(@V0 0)).
 set(B:=LeAt(@shift nat 1 V0)(@lift_closed 2(numeral n))).
 set(env:=under 2(under 1(under 0(fun _=>Bottom)))).
 unfold R4;apply(tLam Foundations.domain_formation).
 assert(tx:Typed J V0(lift_closed Domain))by exact(tV J fzero).
 assert(ta:Typed J A(𝓤 12))by apply(FunctionalCases.good_at_formation J _ tx).
 apply(tLam ta);rewrite shift_arrow,FunctionalBounded.shift_order,<-lift_closed_shift.
 assert(tx':Typed(J & A)(shift V0)(lift_closed Domain))by(rewrite lift_closed_shift;exact(weakening RankSorts _ _ A tx)).
 assert(tb:Typed(J & A)B(𝓤 6))by exact(FunctionalBounded.order_formation _ _ _ tx' (lift_closed_typed _ _ _ (Foundations.numeral_typed n))).
 apply(tLam tb).
 change(Typed(J & A & B)(scoped env(assembled n))(shift(shift(Bounded n V0)))).
 unfold shift at 1 2;rewrite !rename_bounded.
 apply(assembled_typed _ env n).
 - exact(wf_cons _ (wf_cons _ (wf_cons _ wf_empty Foundations.domain_formation)ta)tb).
 - rewrite lift_closed_shift;exact(weakening RankSorts _ _ B tx').
 - change(Typed(J & A & B)(shift V0)(GoodAt(shift(shift V0)))).
   unfold shift;rewrite <-!FunctionalAxioms.rename_good;exact(weakening RankSorts _ _ B(tV(J & A)fzero)).
 - change(Typed(J & A & B)V0(LeAt(shift(shift V0))(lift_closed(numeral n)))).
   pose proof(tV(J & A & B)fzero)as v;change(Typed(J & A & B)V0(shift B))in v;unfold B in v.
   rewrite FunctionalBounded.shift_order,<-lift_closed_shift in v;exact v.
Qed.
Theorem certificate n:certified(bounded_term n)(R4 n)45.
Proof. exact(GroundDegreeRawFamilies.read _ _ 22(GroundDegreeBoundedRank.full n)(typed n)). Qed.
Theorem wires n:exists m,GroundDegreeMarks.labels ε(bounded_term n)m /\ lambda_max m<=45 /\
 volume m<=GroundDegreeWireSize.budget 45(GroundDegreeBoundedSize.budget n).
Proof. exact(closed_wires _ _ _ _ (typed n)(GroundDegreeBoundedRank.full n)(bounded_size n)). Qed.
Print Assumptions certificate.
Print Assumptions wires.
