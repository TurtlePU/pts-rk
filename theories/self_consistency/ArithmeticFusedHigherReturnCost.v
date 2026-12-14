(** Budget the two rank-one SubstituteForm rows and their genuine rank-two
    Apply row in a prescribed worker. The compact result bound is retained. *)
From Stdlib Require Import Arith.PeanoNat.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticFusedOuterRootPriceArithmetic ArithmeticFusedWorkerStep.
Module ArithmeticFusedHigherReturnCost.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation one:=(Succ Zero).
Definition output v:=iterate 3100 v.
Definition room N v:=And (conditions N)(And (Le (iterate 10000 v)(syntax_bound N))
 (And (Le (iterate 10000 v)(worker_bound N))(Le (iterate 10000 v)(normal_bound N)))).
Lemma room_ren N v f:rename_formula f (room N v)=room (rename_parameters f N)(rename_term f v).
Proof. ltac1:(unfold room;cbn [rename_formula];rewrite conditions_rename,iterate_rename;reflexivity). Qed.
Section Guards.
Context (G:list formula) (b n ann t C U:term) (hn:derives G (Le n b)) (ha:derives G (Le ann b)) (ht:derives G (Le t b))
 (hc:derives G (Le C b))(hu:derives G (Le U b)).
Local Opaque iterate height.
Definition body:derives G (Le (ArithmeticFusedWorkerStep.sub one n t U b) (iterate 200 b)).
Proof. ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(b) constr:(ArithmeticFusedWorkerStep.sub one n t U b) constr:(200)
 [(constr:(b),constr:(0),constr:(reflexive G b));(constr:(n),constr:(0),constr:(hn));(constr:(ann),constr:(0),constr:(ha));
  (constr:(t),constr:(0),constr:(ht));(constr:(C),constr:(0),constr:(hc));(constr:(U),constr:(0),constr:(hu))]. Defined.
Definition classifier:derives G (Le (ArithmeticFusedWorkerStep.sub one n C U b) (iterate 200 b)).
Proof. ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(b) constr:(ArithmeticFusedWorkerStep.sub one n C U b) constr:(200)
 [(constr:(b),constr:(0),constr:(reflexive G b));(constr:(n),constr:(0),constr:(hn));(constr:(ann),constr:(0),constr:(ha));
  (constr:(t),constr:(0),constr:(ht));(constr:(C),constr:(0),constr:(hc));(constr:(U),constr:(0),constr:(hu))]. Defined.
Definition application:derives G (Le (ArithmeticFusedWorkerStep.app one n ann t U b) (iterate 200 b)).
Proof. ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(b) constr:(ArithmeticFusedWorkerStep.app one n ann t U b) constr:(200)
 [(constr:(b),constr:(0),constr:(reflexive G b));(constr:(n),constr:(0),constr:(hn));(constr:(ann),constr:(0),constr:(ha));
  (constr:(t),constr:(0),constr:(ht));(constr:(C),constr:(0),constr:(hc));(constr:(U),constr:(0),constr:(hu))]. Defined.
End Guards.
Definition base G v x (b:derives G (Le x v)):derives G (Le x (output v)).
Proof. ltac1:(eapply transitive;[exact b|apply (height_monotone 0 3100),Nat.le_0_l]). Defined.
Definition guards G N v n ann t C U (r:derives G (room N v))(hn:derives G (Le n v))(ha:derives G (Le ann v))
 (ht:derives G (Le t v))(hc:derives G (Le C v))(hu:derives G (Le U v)):derives G (ArithmeticFusedWorkerStep.guards N (output v) one n ann t C U).
Proof.
 ltac1:(assert (cost:derives G (Le (iterate 200 (output v))(worker_bound N))) by
 (unfold output;rewrite <-iterate_add;eapply transitive;[eapply (height_monotone (200+3100) 10000);apply Nat.leb_le;vm_compute;reflexivity|
 exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r)))]);
 unfold ArithmeticFusedWorkerStep.guards;repeat apply and_intro;eapply transitive;
 [eapply body|exact cost|eapply classifier|exact cost|eapply application|exact cost];apply base;assumption).
Defined.
End ArithmeticFusedHigherReturnCost.
Print Assumptions ArithmeticFusedHigherReturnCost.guards.
