(** Uniform physical prices, also when the raw and six work tables are much larger than the inputs. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTreeCodes ArithmeticNumeralExponent ArithmeticNumeralDeductions
 ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticNaturalTotality ArithmeticPairDeductions.
From ManuscriptArithmeticDecoration Require Storage.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementChurchSelector AgreementSelectorStep.
From ManuscriptProjectionCost Require SelectorKey.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma digits G i z(h:i<=128):derives G(Le(numeral i)(it 5 z)).
Proof.
 eapply transitive;[apply ArithmeticNumeralDeductions.order;exact h|].
 Local Ltac power n:=eapply left_equality;[exact(ArithmeticNumeralExponent.power n _)|apply ArithmeticExponentLaws.monotone].
 power 7;eapply transitive;[apply(ArithmeticNumeralDeductions.order 16 7);lia|].
 power 4;power 2;power 1;power 0;apply zero.
Qed.
Lemma ceiling G x z (small:derives G(Le x z)):derives G(Le(Exp(Storage.exponent x))(it 24 z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(Exp(Storage.exponent(Var 0)))G(fun _=>x)z(fun _=>small))as h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma shell G s v z(lim:SelectorKey.charge s<=128)(fit:forall i,derives G(Le(v i)z)):
 derives G(Le(SelectorKey.value s v)(it 32 z)).
Proof.
 eapply transitive;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply SelectorKey.paid_tree,fit]|].
 eapply transitive;[apply(ceiling G _ (it 2(it 5 z)));apply ArithmeticTermTowerBounds.sum_bound;[apply digits,lim|apply ArithmeticTermTowerBounds.increasing]|].
 change(derives G(Le(it 24(it 7 z))(it 32 z)));rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Theorem selector G f v z(fit:forall i,derives G(Le(v i)z)):
 derives G(Le(SelectorKey.key f(v 0)(v 1)(v 2)(v 3)(v 4)(v 5))(it 32 z)).
Proof. rewrite <-SelectorKey.represented;apply shell;[destruct f;vm_compute;lia|exact fit]. Qed.
Definition chain l m r:=binary ETrans(binary ETrans(unary ESym l)m)r.
Definition chain_shape:=let p:=SelectorKey.pair in let t:=SelectorKey.digit in let v:=SelectorKey.slot in
 p(t(tag_number ETrans))(p(p(t(tag_number ETrans))(p(p(t(tag_number ESym))(v 0))(v 1)))(v 2)).
Lemma chain_bound G z l m r (ll:derives G(Le l z))(mm:derives G(Le m z))(rr:derives G(Le r z)):
 derives G(Le(chain l m r)(it 32 z)).
Proof. apply(shell G chain_shape(fun i=>nth i[l;m;r]Zero)z);[vm_compute;lia|intros [|[|[|i]]];cbn[nth];first[assumption|destruct i;apply zero]]. Qed.
Lemma graft G z side e (s:derives G(Le side z))(p:derives G(Le e z)):
 derives G(Le(capacity side e)(it 48 z)).
Proof.
 pose(a:=fun i=>if Nat.eqb i 0 then side else e).
 pose proof(ArithmeticTermTowerBounds.expression_bound(capacity(Var 0)(Var 1))G a z
   ltac:(intros [|i];first[exact s|exact p]))as h.
 rewrite capacity_sub in h;eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Print Assumptions selector.
Print Assumptions graft.
