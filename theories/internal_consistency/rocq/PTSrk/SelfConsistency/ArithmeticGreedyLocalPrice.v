(** A concrete tower allowance for the actual reconstructed syntax and
    ReadN observers. The bound is independent of their witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticFusedZeroBinderPrice ArithmeticGreedyBoundedEndpoint
 ArithmeticGreedyReadbackPrice ArithmeticConstructedStandardReadbackSyntax ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceSuperReplayHeight
 ArithmeticTypedSourceGreedyReplay ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticScopeCarrier ArithmeticRawNormalRecoverySyntax
 ArithmeticCallSyntax ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticParallelPassBounds ArithmeticTypedSourceParallelEntries ArithmeticHereditaryNormalSyntax.
Module ArithmeticGreedyLocalPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation shrunk:=ArithmeticGreedyBoundedEndpoint.seed.
Local Abbreviation q:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation price:=ArithmeticGreedyBoundedEndpoint.price.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation run:=ArithmeticParallelPassBounds.runs.
Local Abbreviation one:=ArithmeticFusedZeroBinderPrice.one.
Local Opaque iterate.
Lemma small_sub n f:subst_term f (ArithmeticFusedDomainQuotation.small n)=ArithmeticFusedDomainQuotation.small (subst_term f n).
Proof. unfold ArithmeticFusedDomainQuotation.small;rewrite ArithmeticRawNormalRecoverySyntax.limit_subst,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma seed_sub n u f:subst_term f (shrunk n u)=shrunk (subst_term f n) (subst_term f u).
Proof. unfold shrunk;cbn [subst_term];rewrite ArithmeticPolynomialWorkerScope.capacity_subst,small_sub;reflexivity. Qed.
Lemma seed_height:height (shrunk (Var 0) (Var 1))=85. Proof. vm_compute;reflexivity. Qed.
Lemma syntax_height:height (sx (Var 0))=58. Proof. vm_compute;reflexivity. Qed.
Lemma normal_height:height (nx (Var 0))=132. Proof. vm_compute;reflexivity. Qed.
Definition endpoint G v u (E:derives G (Le u (Exp(Succ(run v))))):derives G (Le u (iterate 301 v)).
Proof. eapply transitive;[exact E|rewrite (iterate_add 2 299);change (derives G (Le (Exp(Succ(run v))) (Exp(Exp(iterate 299 v)))))].
 apply ArithmeticExponentLaws.monotone;eapply transitive;[apply ArithmeticExponentLaws.lower|apply ArithmeticExponentLaws.monotone,ArithmeticTypedSourceSuperReplayHeight.graph].
Defined.
Local Ltac grow h:=eapply transitive;[exact h|apply height_monotone;lia].
Definition scalar G v p P n u r (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v))
 (BN:derives G (Le n v)) (E:derives G (ArithmeticGreedyBoundedEndpoint.extent (run v) u r)):
 derives G (Le (price P (q v p) n u r) (iterate 958 v)).
Proof.
 assert (B:derives G (Le (shrunk n u) (iterate 386 v))).
 { rewrite (iterate_add 85 301);apply (ArithmeticFusedZeroBinderPrice.two _ _ seed_sub seed_height).
   - eapply transitive;[exact BN|apply increasing].
   - apply endpoint;eapply and_left;exact E. }
 rewrite (iterate_add 308 650);apply ArithmeticGreedyReadbackPrice.limit.
 pose proof (ArithmeticSourceModelWitnesses.carriers G (shrunk n u) (iterate 386 v) B) as M.
 rewrite <-(iterate_add 256 386) in M.
 assert (rr:derives G (Le r (iterate 299 v))) by (eapply transitive;[eapply and_right;exact E|apply ArithmeticTypedSourceSuperReplayHeight.graph]).
 intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];cbn [nth].
 - eapply transitive;[exact S0|apply increasing]. - eapply transitive;[exact N0|apply increasing].
 - eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.graph|apply height_monotone;lia].
 - eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.syntax|apply height_monotone;lia].
 - eapply transitive;[apply ArithmeticTypedSourceGreedyReplay.forms_price|apply height_monotone;lia].
 - grow (and_left _ _ _ M). - grow (and_right _ _ _ M). - eapply transitive;[exact BN|apply increasing].
 - grow rr. - destruct i;apply zero.
Defined.
Definition total G v p P n u r (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v))
 (BN:derives G (Le n v)) (E:derives G (ArithmeticGreedyBoundedEndpoint.extent (run v) u r)):
 derives G (let B:=price P (q v p) n u r in And (Le (sx B) (iterate 1100 v)) (Le (nx B) (iterate 1100 v))).
Proof.
 pose proof (scalar G v p P n u r S0 N0 BN E) as b. apply and_intro.
 - eapply transitive with (t:=iterate (58+958) v);[rewrite iterate_add;eapply (one _ _ ArithmeticConstructedStandardReadbackSyntax.syntax_bound_subst syntax_height);exact b|apply height_monotone;lia].
 - eapply transitive with (t:=iterate (132+958) v);[rewrite iterate_add;eapply (one _ _ ArithmeticConstructedStandardReadbackSyntax.normal_bound_subst normal_height);exact b|apply height_monotone;lia].
Defined.
End ArithmeticGreedyLocalPrice.
Print Assumptions ArithmeticGreedyLocalPrice.total.
