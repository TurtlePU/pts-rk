(** Sample a supplied tower 2^11 positions apart. The fixed-pass service
    and its complete stored table both fit the next sampled value. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticTowerFixedIteration ArithmeticTermTowerBounds
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticSourceWindowBudget ArithmeticAdditionOrder ArithmeticAdditionAssociativity
 ArithmeticMultiplicationOrder ArithmeticNumeralExponent ArithmeticExponentLaws ArithmeticSourceModelWitnesses
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds.
From ManuscriptArithmeticPass Require TowerFunding.
From ManuscriptFixedPass Require Resources.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassRounds Require RoundBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition rate:=Exp(ArithmeticTreeCodes.numeral 11).
Definition index (e:env)i:=Add(e 13)(Mul rate i).
Definition valid (e:env):=ArithmeticTowerSyntax.segment(e 9)(e 10)(e 11)(e 12).
Definition selected (e:env)i v:=digit(e 12)(e 11)(index e i)v.
Lemma index_sub e i f:st f(index e i)=index(mapped(st f)e)(st f i).
Proof. unfold index,rate;cbn [subst_term];rewrite ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma index_ren e i f:rn f(index e i)=index(mapped(rn f)e)(rn f i).
Proof. unfold index,rate;cbn [rename_term];rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma selected_sub e i v f:subst_formula f(selected e i v)=selected(mapped(st f)e)(st f i)(st f v).
Proof. unfold selected;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,index_sub;reflexivity. Qed.
Lemma selected_ren e i v f:rename_formula f(selected e i v)=selected(mapped(rn f)e)(rn f i)(rn f v).
Proof. unfold selected;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,index_ren;reflexivity. Qed.
Lemma valid_sub e f:subst_formula f(valid e)=valid(mapped(st f)e).
Proof. apply ArithmeticTowerRowSyntax.segment_subst. Qed.
Lemma valid_ren e f:rename_formula f(valid e)=valid(mapped(rn f)e).
Proof. apply ArithmeticTowerRowSyntax.segment_rename. Qed.
Lemma index_mono G e i j (I:derives G(Le i j)):derives G(Le(index e i)(index e j)).
Proof. apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone,I. Qed.
Lemma distance G e i:derives G(Le(ArithmeticTowerFixedIteration.advance 1024(index e i))(index e(Succ i))).
Proof.
 eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 eapply transitive with(t:=Add(index e i)rate).
 - apply ArithmeticAdditionOrder.right_monotone;eapply left_equality;[exact(ArithmeticNumeralExponent.power 10 G)|apply ArithmeticExponentLaws.step].
 - eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
   eapply right_equality;[apply addition_right,symmetry,arithmetic,multiplication_successor|apply reflexive].
Qed.
Lemma budgets G e i v next w (S:derives G(valid e))(last:derives G(Le(index e(e 0))(e 9)))
 (I:derives G(Le(Succ i)(e 0)))(old:derives G(selected e i v))(new:derives G(selected e(Succ i)next))(W:derives G(Le w v)):
 derives G(And(Le(Resources.service w)next)(Le(RoundBudget.table_bound(Resources.store w))next)).
Proof.
 pose(B:=ArithmeticSourceWindowBudget.repeated 1024 G _ _ _ _ _ _ _ _ S (distance G e i)
  (transitive _ _ _ _ (index_mono _ _ _ _ I) last) old new).
 apply and_intro;[eapply transitive;[exact(RoundBudget.service _ _ _ W)|eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone|exact B]]|
 exact(transitive _ _ _ _ (RoundBudget.tables _ _ _ W) B)].
 unfold RoundBudget.service_levels,TowerFunding.stride;pose proof RoundBudget.receiver_fits;lia.
Qed.
Lemma strict_degree G l low i r z (E:derives G(Eq l(Add(Succ i)r)))(cap:derives G(Le(Add low l)(Succ z))):
 derives G(Le(Add low r)z).
Proof.
 apply ArithmeticDiscreteOrder.reflects;eapply transitive;[|exact cap].
 eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.right_monotone;eapply right_equality;[apply symmetry;exact E|].
 eapply right_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticDigitBounds.extend_left.
Qed.
Lemma first G e v (H:derives G(digit(e 12)(e 11)(e 13)v)):derives G(selected e Zero v).
Proof. eapply ArithmeticTowerRowSyntax.digit_index;[|exact H].
 eapply transitivity;[apply symmetry,arithmetic,addition_zero|].
 apply addition_right,symmetry,arithmetic,multiplication_zero.
Qed.
