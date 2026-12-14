(** A pass returns an actual original checker at its output width.
    That width and its pass history fit in one fixed block of the source
    tower, regardless of the numeric code of the current term. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticBoundedDigits
 ArithmeticTowerSyntax ArithmeticFiniteSetActions ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticNumericEnvelopes.
From ManuscriptArithmeticPass Require TowerFunding Workspace.
From ManuscriptFixedPass Require Resources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation height := ArithmeticTermTowerBounds.height.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation cap := ArithmeticFiniteSetActions.capacity.
Definition receiver_levels := height (Resources.small (Var 0)).
Definition service_levels := TowerFunding.stride + receiver_levels.
Definition history_levels := 256 + service_levels.

Lemma receiver_fits : receiver_levels <= 300.
Proof. vm_compute;lia. Qed.

Lemma receiver G w z (W : derives G (Le w z)) : derives G (Le (Resources.small w) (it receiver_levels z)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (Resources.small (Var 0)) G (fun _=>w) z (fun _=>W)) as P.
 rewrite Resources.small_sub in P. exact P.
Qed.
Lemma service G w z (W : derives G (Le w z)) : derives G (Le (Resources.service w) (it service_levels z)).
Proof.
 unfold Resources.service,service_levels;rewrite ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[apply TowerFunding.next_bound|apply ArithmeticTermTowerBounds.monotone,receiver,W].
Qed.
Lemma history G w z (W : derives G (Le w z)) : derives G (Le (Resources.store w) (it history_levels z)).
Proof. unfold Resources.store,Workspace.price,history_levels;rewrite ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.monotone,service,W. Qed.
Definition table_bound z:=cap (Succ z).
Lemma tables G w z (W : derives G (Le w z)) :
 derives G (Le (table_bound (Resources.store w)) (it 1024 z)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (table_bound (Var 0)) G (fun _=>Resources.store w)
   (it history_levels z) (fun _=>history _ _ _ W)) as P.
 eapply transitive;[exact P|]. rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone. unfold history_levels,service_levels,TowerFunding.stride.
 change (height (table_bound (Var 0)) + (256+(354+receiver_levels)) <= 1024).
 assert (small:height (table_bound (Var 0))<=16) by (vm_compute;lia). pose proof receiver_fits;lia.
Qed.
Lemma next_width G w z h M b T i v (sg:derives G (ArithmeticTowerSyntax.segment h M b T))
 (room:derives G (Le (ArithmeticTowerFixedIteration.advance 1024 i) h))
 (old:derives G (digit T b i z)) (next:derives G (digit T b (ArithmeticTowerFixedIteration.advance 1024 i) v))
 (W:derives G (Le w z)) : derives G (Le (Resources.service w) v).
Proof.
 eapply right_equality;[apply ArithmeticEquality.symmetry; eapply (ArithmeticTowerFixedIteration.repeated 1024);
   [exact sg|exact room|exact next|exact old]|].
 eapply transitive;[exact(service _ _ _ W)|apply ArithmeticTermTowerBounds.height_monotone].
 unfold service_levels,TowerFunding.stride;pose proof receiver_fits;lia.
Qed.
Print Assumptions next_width.
Print Assumptions tables.
