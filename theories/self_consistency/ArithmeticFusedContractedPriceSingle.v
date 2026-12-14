(** The numerical carriers of a concrete single-replacement model depend only
    on the two original checker bounds. Its eight outputs fit the same cut. *)
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticFusedOuterRootPriceArithmetic ArithmeticHereditaryNormalSetup
 ArithmeticTypedSingleSetup ArithmeticTypedSingleModelLimits ArithmeticTypedLiftModelLimits ArithmeticTypedModelSyntax
 ArithmeticDigitBounds ArithmeticAdditionCancellation.
Module ArithmeticFusedContractedPriceSingle.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Opaque iterate height.
Definition bounds P B:=And (Le (syntax_bound P) B)(And (Le (normal_bound P) B)(And (Le (worker_bound P) B)(Le (entry_bound P) B))).
Definition pack G W R N T A B (limit:derives G (Le (ArithmeticTypedModelSyntax.model_limit W) B)):
 derives G (bounds (ArithmeticTypedModelSyntax.instance W R N T A) B).
Proof.
 ltac1:(unfold bounds;unfold ArithmeticTypedModelSyntax.model_limit in limit;repeat apply and_intro;
 eapply transitive;[|exact limit| |exact limit| |exact limit| |exact limit];
 repeat first [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left]]).
Defined.
Section Single.
Context (G:list formula) (B:term) (P:parameters) (R V IR IV IT IU IA:term) (tags:nat->term).
Let H:=ArithmeticTypedSingleModelLimits.instance P R V IR IV IT IU IA tags.
Let template:=ArithmeticTypedSingleModelLimits.template P.
Let shifts:=ArithmeticTypedLiftModelLimits.source_instance P tags.
Let W:=ArithmeticTypedLiftModelLimits.worker_instance P template tags.
Let extra:=ArithmeticTypedLiftModelLimits.target_instance P template tags.
Let Y:=ArithmeticTypedLiftModelLimits.new_source_seed shifts W.
Let Z:=ArithmeticTypedLiftModelLimits.new_target_seed extra W.
Variables (bs:derives G (Le (syntax_bound P) B))(bn:derives G (Le (normal_bound P) B)).
Definition source_price:derives G (Le (ArithmeticTypedModelSyntax.model_limit Y) (iterate 1000 B)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(B) constr:(ArithmeticTypedModelSyntax.model_limit Y) constr:(1000)
 [(constr:(syntax_bound P),constr:(0),constr:(bs));(constr:(normal_bound P),constr:(0),constr:(bn))].
Defined.
Definition target_price:derives G (Le (ArithmeticTypedModelSyntax.model_limit Z) (iterate 1000 B)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(B) constr:(ArithmeticTypedModelSyntax.model_limit Z) constr:(1000)
 [(constr:(syntax_bound P),constr:(0),constr:(bs));(constr:(normal_bound P),constr:(0),constr:(bn))].
Defined.
Definition pay:derives G (And (bounds (ArithmeticTypedSingleSetup.new_source H) (iterate 1000 B))
 (bounds (ArithmeticTypedSingleSetup.target H) (iterate 1000 B))).
Proof. ltac1:(apply and_intro;eapply pack;first [exact source_price|exact target_price]). Defined.
End Single.
End ArithmeticFusedContractedPriceSingle.
Print Assumptions ArithmeticFusedContractedPriceSingle.pay.
