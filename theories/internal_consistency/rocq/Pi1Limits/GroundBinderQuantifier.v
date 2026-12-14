(** Combine the original four bounded quantifier constructors into a decision
    whose correctness is the arithmetic truth of the matrix at the inputs. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From FiniteReflection Require Reading.
From Pi1Limits Require Import GroundDegreeShape GroundProofArguments GroundBinderMatrix GroundBinderDecision.
From Pi1Limits Require GroundBinderEvaluated GroundBinderEstimate GroundBinderLiteral GroundBinderValue
 GroundBinderPick GroundProofAtoms GroundProofMatrix GroundProofSubstitution.
Import ListNotations DirectRKernel.Core Structural Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition clause {k} (p:formula(S k)) b every:=
 if every:bool then universal(implication(GroundBinderLiteral.range b)p)
 else existential(conjunction(GroundBinderLiteral.range b)p).
Definition run {n} (p:formula(S n)) (b:FirstOrder.term n)(sub:program p) every:program(clause p b every).
Proof.
 destruct sub as[cs produce].
 set(c:=cs+GroundBinderEvaluated.height p every b+GroundBinderPick.operator_bound p (negb every) b+
  GroundBinderEstimate.bound). exists(S c);intro v.
 set(N:=GroundProofAtoms.value v b). set(M:=largest n v).
 set(child:=fun i=>produce(push v i)). set(test:=fun i=>bit(child i)).
 set(row:=fun i=>GroundBinderDecision.term(child i)).
 assert(child_type:forall i, Typed ε (row i)(translate_formula(signed(test i)p)
    (fin_match(@lift_closed 0 (Codes.numeral i))(digits v)))).
 { intro i;rewrite <-instance;exact(typed(child i)). }
 assert(child_cap:forall i,stamp(row i)<=c)by(intro i;unfold row;pose proof(paid(child i));unfold c;lia).
 assert(child_truth:forall i,test i=true<->GroundProofMatrix.truth p(push v i))by(intro;apply correct).
 destruct(GroundProofMatrix.scan test every N) as[all|[i [inside off]]].
 - set(W:=maximum(fun i=>nodes(row i))N).
   assert(bank:forall i,i<=N-> Typed ε (row i)(translate_formula(signed every p)
      (fin_match(@lift_closed 0 (Codes.numeral i))(digits v))) /\ stamp(row i)<=c /\ nodes(row i)<=W).
   { intros i sm;split;[rewrite <-(all i sm);apply child_type|split;[apply child_cap|exact(maximum_ok _ i N sm)]]. }
   destruct(GroundBinderEvaluated.construct p every b v M row c W ltac:(unfold c;lia) (largest_ok n v) bank)as[ty [size cap]].
   refine(Result every _ _ _ cap).
   + destruct every;cbn [clause GroundProofMatrix.truth];split;try reflexivity;try discriminate.
     * intros _ i sm. apply child_truth,all. change(i<=GroundProofAtoms.value(push v i)(Reading.raise b))in sm.
       unfold push in sm;now rewrite GroundProofMatrix.raised in sm.
     * intros[i [sm pos]]. apply child_truth in pos.
       change(i<=GroundProofAtoms.value(push v i)(Reading.raise b))in sm.
       unfold push in sm;rewrite GroundProofMatrix.raised in sm;rewrite(all i sm)in pos;discriminate.
   + destruct every;exact ty.
 - assert(match_bit:test i=negb every)by(destruct every,(test i);cbn;congruence).
   set(eqv:=GroundBinderValue.witness v b).
   assert(eval:Typed ε eqv(EqAt(translate_term(digits v)b)(lift_closed(Codes.numeral N)))).
   { rewrite lift_closed_zero,GroundBinderValue.represented;apply GroundBinderValue.typed. }
   assert(eqcap:stamp eqv<=c)by(eapply Nat.le_trans;[apply GroundBinderEstimate.stamp_tree,(GroundBinderEstimate.tree v b)|unfold c;lia]).
   pose proof(child_type i)as input;rewrite match_bit in input.
   destruct(GroundBinderPick.construct p (negb every)b v N i(row i)eqv c(N+M) ltac:(unfold c;lia)
    inside ltac:(lia) ltac:(intro j;pose proof(largest_ok n v j);unfold M;lia) eval eqcap input (child_cap i))as[ty [sz fee]].
   refine(Result (negb every) _ _ _ (Nat.le_trans _ _ _ fee (Nat.le_succ_diag_r c))).
   + destruct every;cbn [clause GroundProofMatrix.truth negb] in *;split;try discriminate;try reflexivity.
     * intro positive;specialize(positive i). exfalso;apply off,child_truth,positive.
       change(i<=GroundProofAtoms.value(push v i)(Reading.raise b));unfold push;rewrite GroundProofMatrix.raised;apply inside.
     * intro;exists i;split;[|apply child_truth,match_bit].
       change(i<=GroundProofAtoms.value(push v i)(Reading.raise b));unfold push;rewrite GroundProofMatrix.raised;apply inside.
   + destruct every;exact ty.
Defined.
Print Assumptions run.
