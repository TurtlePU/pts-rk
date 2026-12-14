(** Observe a scoped variable or sort as atomic in a joint checker which
    also sees a given normal body, then normalize their literal substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticWorkerBodyAtomicSyntax ArithmeticAtomicContractumObserver ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticModelCarrier
 ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticFusedHigherScopedLeaf.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation leaf b x:=(unary (ArithmeticNormalConstructors.leaf_tag b) x). Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition seed P W n t:=Add (Add (syntax_bound P)(normal_bound P))(Add W (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AtomicNormal [n;t])).
Lemma seed_ren P W n t f:rn f (seed P W n t)=seed (rename_parameters f P)(rn f W)(rn f n)(rn f t).
Proof. unfold seed,ArithmeticNormalizedProgram.query;cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition caps G P W n t:derives G (And (Le (syntax_bound P)(seed P W n t))(And (Le (normal_bound P)(seed P W n t))
 (And (Le W(seed P W n t))(Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AtomicNormal [n;t])(seed P W n t))))).
Proof.
 unfold seed;repeat apply and_intro.
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticDigitBounds.extend_left.
 - eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticDigitBounds.extend_left.
Defined.
Theorem substitute G b P B R n body a z X (mp:derives G (conditions P))(m:derives G (model B R (Succ B)))
 (raw:derives G (fact R (Succ B) Substitute [Zero;leaf b a;body;z]))(nb:derives G (nf P (Succ n)body))(scope:sc G n (leaf b a))
 (use:forall J f N,mv G J f->derives J (conditions N)->derives J (nf N (rn f n)(rn f z))->derives J (rename_formula f X)):derives G X.
Proof.
 destruct scope as [W [T [ms st]]].
 eapply (ArithmeticSourceModelWitnesses.with_model G (seed P W n (leaf b a)));intros J f C H V E move _ _ _ _ mj.
 set (p:=rename_parameters f P);pose (K:=seed p (rn f W)(rn f n)(leaf b (rn f a))).
 rewrite seed_ren,ArithmeticArgumentPruning.unary_rename in mj;fold p K in mj;set (N:=ArithmeticTypedModelSyntax.instance K C H V E) in mj.
 pose (cash:=caps J p (rn f W)(rn f n)(leaf b (rn f a))).
 pose (sx:=ArithmeticTypedModelSyntax.syntax_cover J K);pose (nx:=ArithmeticTypedModelSyntax.normal_cover J K).
 pose proof (move _ mp) as mm;rewrite conditions_rename in mm;pose proof (move _ nb) as nb0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nb0.
 pose proof (move _ st) as st0;rewrite fact_rename in st0;cbn [map] in st0;rewrite ArithmeticArgumentPruning.unary_rename in st0.
 pose proof (move _ ms) as ms0;rewrite model_rename in ms0.
 assert (decl:derives J (fact (syntax_table N)(Succ(syntax_bound N)) Scope [rn f n;leaf b (rn f a)])).
 { eapply ArithmeticModelCarrier.original_fact;[eapply ArithmeticOrderDeductions.transitive;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cash)))|exact sx]|exact ms0|exact (original_model _ _ mj)|exact st0]. }
 pose (atom:=ArithmeticNormalConstructors.leaf J b _ _ _ _ _ _ (normal_model _ _ mj)decl
 (ArithmeticOrderDeductions.transitive J _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cash)))nx)).
 pose (body1:=ArithmeticAtomicContractumObserver.transport J true p N (Succ(rn f n))(rn f body) mm mj
 (ArithmeticOrderDeductions.transitive J _ _ _ (and_left _ _ _ cash)sx)
 (ArithmeticOrderDeductions.transitive J _ _ _ (and_left _ _ _ (and_right _ _ _ cash))nx) nb0).
 pose proof (move _ m) as old;rewrite model_rename in old;pose proof (move _ raw) as r0;rewrite fact_rename in r0;cbn [map] in r0;rewrite ArithmeticArgumentPruning.unary_rename in r0.
 eapply (ArithmeticAtomicContractumObserver.fresh J N (rn f B)(rn f R)(rn f body)(rn f n)Zero (leaf b(rn f a))(rn f z));
 [exact mj|exact old|exact r0|exact body1|exact atom|apply zero|].
 intros L g Q lift model result;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !ArithmeticEquality.rename_term_comp in result.
 eapply (use L (fun i=>g(f i)) Q (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move lift));assumption.
Qed.
End ArithmeticFusedHigherScopedLeaf.
Print Assumptions ArithmeticFusedHigherScopedLeaf.substitute.
