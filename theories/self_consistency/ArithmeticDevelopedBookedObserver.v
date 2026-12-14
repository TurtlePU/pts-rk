(** Put the actual greedy-history graphs in the observer of the captured
    classifier before purchasing its source queries. The copy, selected
    occurrence and lexical permissions refer to the same physical mark. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticRankedSubstitutionSyntax ArithmeticUniformStampObservers ArithmeticUniformContractumRows ArithmeticUniformSweepInduction
 ArithmeticStampCopySupply ArithmeticUniformContractumSupply ArithmeticGuardedContractumAmbient ArithmeticObservedPassScope ArithmeticParallelPassObservation
 ArithmeticFusedSelectedObserver ArithmeticFusedSelectedLive ArithmeticFusedSelectedQueryStart ArithmeticLiftedPassStorage ArithmeticLiftedPassSupply
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedBookedObserver.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation pkt:=ArithmeticFusedSelectedObserver.packet. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation keep:=ArithmeticFusedSelectedLive.keep. Local Abbreviation insert:=ArithmeticLiftedPassSupply.insert.
Local Abbreviation stamp:=ArithmeticFusedSelectedLive.exact_stamp. Local Abbreviation active:=ArithmeticFusedSelectedQueryStart.active.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation cost:=ArithmeticObservedPassScope.cost.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Definition lift G p s o e C l h (S:pkt G p s o e C l h) J f (m:ext G J f):pkt J(rr f p)(rr f s)(rr f o)(rn f e)(rn f C)(rn f l)(rn f h).
Proof.
 destruct S as [I E D M K R U A O];constructor;try solve[apply(m _ I)|apply(m _ E)|apply(m _ D)].
 - pose proof(m _ M)as z;rewrite ArithmeticUniformStampObservers.models_ren in z;exact z.
 - pose proof(m _ K)as z;unfold ArithmeticUniformSweepInduction.scope in z;rewrite ArithmeticCheckerFacts.fact_rename in z;exact z.
 - pose proof(m _ R)as z;rewrite ArithmeticCheckerFacts.model_rename in z;exact z.
 - pose proof(m _ U)as z;unfold ArithmeticRankedSubstitutionSyntax.replaced in z;rewrite ArithmeticCheckerFacts.fact_rename in z;exact z.
 - pose proof(m _ A)as z;unfold ArithmeticUniformContractumSupply.certified in z;cbn[rename_formula]in z;rewrite ArithmeticStampCopySupply.graph_rename,ArithmeticGuardedContractumAmbient.copy_ren in z;exact z.
 - pose proof(m _ O)as z;unfold ArithmeticUniformContractumRows.fixed in z;cbn[rename_formula]in z;rewrite ArithmeticUniformStampObservers.row_ren,ArithmeticGuardedContractumAmbient.all_ren,ArithmeticUniformStampObservers.guard_ren in z;exact z.
Defined.
Definition install G p s o e C l h (S:pkt G p s o e C l h) W R A B:pkt G(insert p W R A B)s o e C l h.
Proof. destruct S;constructor;assumption. Defined.
Theorem buy G p s o q C l h X (S:pkt G p s o(cost q)C l h)(F:derives G(frame q))
 (go:forall J f A B,ext G J f->let q':=rr f q in let p':=insert(rr f p)(q' 2)(q' 1)A B in let s':=rr f s in let o':=rr f o in
  pkt J p' s' o'(cost q')(rn f C)(rn f l)(rn f h)->derives J(ready(keep p' s' o')q')->
  derives J(active(keep p' s' o')q'(s' 9)(s' 26)(s' 36)(s' 32))->derives J(stamp(keep p' s' o')(s' 9)(s' 26)(s' 36)(rn f l)(s' 32)(rn f h))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticLiftedPassSupply.allocate G p q);intros J f A B m R.
 pose(P:=lift _ _ _ _ _ _ _ _ S J f m);rewrite ArithmeticObservedPassScope.cost_ren in P.
 pose(T:=install _ _ _ _ _ _ _ _ P (rn f(q 2))(rn f(q 1))A B).
 pose proof(m _ F)as F';rewrite ArithmeticParallelPassObservation.frame_rename in F'.
 eapply(go J f A B m);[exact T|exact R|exact(ArithmeticFusedSelectedLive.at_pass _ _ _ _ _ _ _ _ T F')|exact(ArithmeticFusedSelectedLive.literal _ _ _ _ _ _ _ _ T)].
Qed.
End ArithmeticDevelopedBookedObserver.
Print Assumptions ArithmeticDevelopedBookedObserver.buy.
