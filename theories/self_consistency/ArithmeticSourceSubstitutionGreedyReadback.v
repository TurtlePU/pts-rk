(** Read the original, unnormalized substitution by following its counted
    source prefix and the actual stored greedy suffix to a normal endpoint. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses ArithmeticSeededGreedyReadback
 ArithmeticSourceSubstitutionPrefixModels ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticReadbackCommonChain ArithmeticLambdaWorkerProfile ArithmeticParallelPassObservation
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticConstructedStandardReadbackSyntax ArithmeticHereditaryNormalSetup ArithmeticFiniteSetActions.
Module ArithmeticSourceSubstitutionGreedyReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation normal_model:=ArithmeticNormalizedFacts.model.
Local Abbreviation nf C N n u:= (ArithmeticNormalizedFacts.fact C (Succ N) ArithmeticNormalizedProgram.Normal [n;u]).
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation start:=ArithmeticSeededGreedyReadback.start.
Local Abbreviation budget:=ArithmeticSeededGreedyReadback.budget.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation common:=ArithmeticStandardChainSyntax.common.
Local Abbreviation path:=ArithmeticSourceSubstitutionPrefixModels.path.
Local Abbreviation site:=ArithmeticSourceSubstitutionPrefixModels.site.
Local Abbreviation limit:=ArithmeticSourceSubstitutionPrefixModels.limit.
Local Abbreviation storage:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition observers B U F H L i:=nth i [B;B;B;B;U;F;H;L] Zero.
Definition from_path G q J T N C n s y u r B U F H L k
 (M:derives G (frame q)) (CM:derives G (common B U F H L)) (A:derives G (path B U L n s y k)) (MJ:derives G (model J T (Succ J)))
 (MN:derives G (normal_model N T (Succ J) C (Succ N))) (PF:derives G (prefix (q 0) (q 5) n y u r)) (NF:derives G (nf C N n u)):
 derives G (out (budget q B J N n s k r) n s u).
Proof.
 pose proof (and_left _ _ _ A) as scoped.
 eapply ex_elim;[exact (and_right _ _ _ A)|];unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,ArithmeticSeededGreedyReadback.budget_ren.
 match goal with |-derives (?A0::?K) _=>assert (m:move G (A0::K) S) by (intros X D;apply under,renaming;exact D) end.
 eapply (ArithmeticSeededGreedyReadback.from_prefix_at _ (ren S q) (observers (shift_term B)(shift_term U)(shift_term F)(shift_term H)(shift_term L))
 (shift_term J)(shift_term T)(shift_term N)(shift_term C)(shift_term n)(shift_term s)(Var 0)(shift_term y)(shift_term u)(shift_term r)(shift_term k)).
 - eapply and_left;apply here.
 - carry m M ArithmeticParallelPassObservation.frame_rename.
 - apply and_intro;[carry m CM ArithmeticStandardChainSyntax.common_rename|apply and_intro;[carry m scoped fact_rename|eapply and_right;apply here]].
 - carry m MJ model_rename.
 - carry m MN ArithmeticNormalizedFacts.model_rename.
 - carry m PF ArithmeticLambdaWorkerProfile.prefix_rename.
 - carry m NF ArithmeticNormalizedFacts.fact_rename.
Defined.
Definition price P a q J N r:=budget q (site P a) J N (a 4) (a 9) (limit P a) r.
Lemma price_ren P a q J N r f:rename_term f (price P a q J N r)=price (rename_parameters f P) (ren f a) (ren f q) (rename_term f J)(rename_term f N)(rename_term f r).
Proof. unfold price;rewrite ArithmeticSeededGreedyReadback.budget_ren,ArithmeticSourceSubstitutionPrefixModels.site_ren,ArithmeticSourceSubstitutionPrefixModels.limit_ren;reflexivity. Qed.
Theorem read G P (a:fs) q J T N C u r (D:derives G (ArithmeticSourceSubstitutionPrefixModels.data P a)) (M:derives G (frame q))
 (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N)))
 (PF:derives G (prefix (q 0) (q 5) (a 4) (a 10) u r)) (NF:derives G (nf C N (a 4) u)):
 derives G (out (price P a q J N r) (a 4) (a 9) u).
Proof.
 pose proof (ArithmeticSourceSubstitutionPrefixModels.construct G P a D) as b.
 eapply (eliminate 4 _);[|exact b];unfold raise;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename;unfold price;rewrite ArithmeticSeededGreedyReadback.budget_ren.
 match goal with |-derives (?A0::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 4 (storage(Succ(site P a))) G A0) as m;pose proof (here K A0) as h end.
 set (f:=fun i=>4+i).
 pose proof (and_left _ _ _ h) as cm;pose proof (and_right _ _ _ h) as pa.
 eapply (from_path _ (ren f q) (up 4 J)(up 4 T)(up 4 N)(up 4 C) (up 4(a 4))(up 4(a 9))(up 4(a 10))(up 4 u)(up 4 r)
 (up 4(site P a))(Var 3)(Var 2)(Var 1)(Var 0)(up 4(limit P a))).
 - carry m M ArithmeticParallelPassObservation.frame_rename. - exact cm. - exact pa.
 - carry m MJ model_rename. - carry m MN ArithmeticNormalizedFacts.model_rename. - carry m PF ArithmeticLambdaWorkerProfile.prefix_rename. - carry m NF ArithmeticNormalizedFacts.fact_rename.
Qed.
End ArithmeticSourceSubstitutionGreedyReadback.
Print Assumptions ArithmeticSourceSubstitutionGreedyReadback.read.
