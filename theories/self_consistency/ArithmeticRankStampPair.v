(** Open the bounded decorations of two subterms in a shared context. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions
 ArithmeticDomainSyntax ArithmeticHereditaryNormalSetup ArithmeticRankStampWitness ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticRankStampPair.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticRankStampWitness.ArithmeticRankStampWitness.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Lemma compose P f q:rename_parameters q (rename_parameters f P)=rename_parameters (fun v=>q (f v)) P.
Proof. unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply rename_term_comp. Qed.
Definition pair G P Z n x i k y j X (L:derives G (output P Z n x i)) (R:derives G (output P Z k y j))
 (use:forall K f,mv G K f->forall l h r d,derives K (payload (rename_parameters f P) (rename_term f Z) (rename_term f n) (rename_term f x) (rename_term f i) l h)->
 derives K (payload (rename_parameters f P) (rename_term f Z) (rename_term f k) (rename_term f y) (rename_term f j) r d)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply open_output;[exact L|]. intros C f m l h E.
 pose proof (m _ R) as R0;rewrite output_ren in R0.
 eapply open_output;[exact R0|]. intros J q z r d F.
 pose proof (z _ E) as A;rewrite payload_ren,compose,!rename_term_comp in A;rewrite compose,!rename_term_comp in F.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply use;[|exact A|exact F]. intros Y H;pose proof (z _ (m _ H)) as P0;rewrite ArithmeticDomainSyntax.rename_formula_comp in P0;exact P0.
Defined.
End ArithmeticRankStampPair.
Print Assumptions ArithmeticRankStampPair.pair.
