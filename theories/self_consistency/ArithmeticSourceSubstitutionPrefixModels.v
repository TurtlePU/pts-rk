(** Construct both common Standard observers from the two original child
    readbacks, the source substitution and the substitution of the normal
    children. The resulting prefix is bounded independently of its tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticSourceSubstitutionPrefixPoint ArithmeticSourceSubstitutionPrefix
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedSourcePackets
 ArithmeticHereditaryNormalSetup ArithmeticReadbackCommonChain ArithmeticConstructedSubstitutionSyntax ArithmeticCountedModelBounds ArithmeticStandardSubstitutionBudget
 ArithmeticStandardChainSyntax ArithmeticSubstitutionReadbackSquare ArithmeticSubstitutionSquareCapacity ArithmeticUniformSubstitutionReadback ArithmeticCommonStandardChain
 ArithmeticFiniteSetActions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticNormalizedFacts ArithmeticNormalizedProgram.
Module ArithmeticSourceSubstitutionPrefixModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term).
Local Abbreviation common:=ArithmeticStandardChainSyntax.common.
Local Abbreviation counted:=ArithmeticReadbackCommonChain.counted.
Local Abbreviation subrow:=ArithmeticSourceSubstitutionPrefixPoint.subrow.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation storage:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let k:=constr:(and_right _ _ _ H) in get k].
Definition data P (a:fs):=And (conditions P) (And (model (a 0) (a 1) (Succ(a 0))) (And (subrow (a 0) (a 1) (a 5) (a 7) (a 9))
 (And (model (a 2) (a 3) (Succ(a 2))) (And (subrow (a 2) (a 3) (a 6) (a 8) (a 10))
 (And (read P (Succ(a 4)) (a 7) (a 11) (a 8)) (read P (a 4) (a 5) (a 12) (a 6))))))).
Lemma data_ren P a f:rename_formula f (data P a)=data (rename_parameters f P) (ren f a).
Proof. unfold data,subrow,read;cbn [rename_formula];rewrite conditions_rename,!model_rename,!fact_rename,!ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Definition base P:=ArithmeticReadbackCommonChain.limit (syntax_bound P) (normal_bound P).
Definition site P (a:fs):=Add (ArithmeticSubstitutionSquareCapacity.limit (base P)) (Add (a 0) (a 2)).
Definition limit P (a:fs):=ArithmeticStandardSubstitutionBudget.charge (a 11) (ArithmeticCountedModelBounds.nodes (base P)) (a 12).
Lemma base_ren P f:rename_term f (base P)=base (rename_parameters f P).
Proof. apply ArithmeticUniformSubstitutionReadback.readback_limit_rename. Qed.
Lemma site_ren P a f:rename_term f (site P a)=site (rename_parameters f P) (ren f a).
Proof. unfold site;cbn [rename_term];rewrite ArithmeticSubstitutionSquareCapacity.limit_rename,base_ren;reflexivity. Qed.
Lemma limit_ren P a f:rename_term f (limit P a)=limit (rename_parameters f P) (ren f a).
Proof. unfold limit,ArithmeticStandardSubstitutionBudget.charge;cbn [rename_term];rewrite ArithmeticCountedModelBounds.nodes_rename,base_ren;reflexivity. Qed.
Definition path B R S n s y k:=And (fact R (Succ B) Scope [n;s]) (counted B S n s k y).
Lemma path_ren B R S n s y k f:rename_formula f (path B R S n s y k)=path (rename_term f B) (rename_term f R) (rename_term f S)
 (rename_term f n) (rename_term f s) (rename_term f y) (rename_term f k).
Proof. unfold path;cbn [rename_formula];rewrite fact_rename,ArithmeticReadbackCommonChain.counted_rename;reflexivity. Qed.
Definition fields W O Z U N H S (a:fs) i:=nth i [W;O;a 0;a 1;a 2;a 3;Z;U;N;H;S;a 4;a 5;a 6;a 7;a 8;a 9;a 10;a 11;a 12] Zero.
Definition in_models G P a O F H S U N J L (D:derives G (data P a)) (W:derives G (common (base P) O F H S)) (Z:derives G (common (site P a) U N J L)):
 derives G (path (site P a) U L (a 4) (a 9) (a 10) (limit P a)).
Proof.
 pose (p:=fields (base P) O (site P a) U N J L a).
 pose proof (and_left _ _ _ D) as MP.
 pose proof (original_model _ _ MP) as mo;pose proof (normal_model _ _ MP) as mn.
 assert (input:forall n t c u,derives G (read P n t c u)->derives G (ArithmeticReadbackCommonChain.result (base P) O F S n t c u)).
 {intros n t c u h;eapply (ArithmeticReadbackCommonChain.export G (syntax_bound P) (normal_bound P) (syntax_table P) (normal_table P));[apply and_intro;[exact mo|apply and_intro;assumption]|exact W|apply ArithmeticReadbackCommonChain.capacity]. }
 pose proof (input (Succ(a 4)) (a 7) (a 11) (a 8) ltac:(get D)) as b.
 pose proof (input (a 4) (a 5) (a 12) (a 6) ltac:(get D)) as x.
 apply (ArithmeticSourceSubstitutionPrefix.connect G p F H S);[|exact W|exact b|exact x].
 unfold ArithmeticSourceSubstitutionPrefixPoint.setup;apply and_intro;[exact (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ W)|apply and_intro;[exact Z|]].
 apply and_intro;[apply ArithmeticSubstitutionSquareCapacity.from_bound,ArithmeticAdditionCancellation.extend_right|apply and_intro].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - apply and_intro;[eapply transitive;apply ArithmeticDigitBounds.extend_left|apply and_intro].
   + unfold ArithmeticSourceSubstitutionPrefixPoint.sources;apply and_intro;[|apply and_intro;[|apply and_intro]];get D.
   + apply and_intro;[eapply and_left;exact b|eapply and_left;exact x].
Defined.
Definition with_common G P a U N J L (D:derives G (data P a)) (Z:derives G (common (site P a) U N J L)):
 derives G (path (site P a) U L (a 4) (a 9) (a 10) (limit P a)).
Proof.
 eapply (eliminate 4 _);[|exact (ArithmeticCommonStandardChain.construct G (base P))];unfold raise;rewrite path_ren,site_ren,limit_ren.
 match goal with |-derives (?F::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 4 (storage (Succ(base P))) G F) as m;pose proof (here K F) as w end.
 set (f:=fun i=>4+i);eapply (in_models _ (rename_parameters f P) (ren f a) (Var 3) (Var 2) (Var 1) (Var 0) (up 4 U) (up 4 N) (up 4 J) (up 4 L)).
 - pose proof (m _ D) as d;rewrite data_ren in d;exact d.
 - rewrite <-(base_ren P f);exact w.
 - pose proof (m _ Z) as z;rewrite ArithmeticStandardChainSyntax.common_rename,site_ren in z;exact z.
Defined.
Definition bundle P (a:fs):=exists_block 4 (storage(Succ(site P a)))
 (And (common (up 4 (site P a)) (Var 3) (Var 2) (Var 1) (Var 0))
 (path (up 4 (site P a)) (Var 3) (Var 0) (up 4(a 4)) (up 4(a 9)) (up 4(a 10)) (up 4(limit P a)))).
Theorem construct G P a (D:derives G (data P a)):derives G (bundle P a).
Proof.
 pose proof (ArithmeticCommonStandardChain.construct G (site P a)) as M.
 unfold bundle;refine (ArithmeticBoundedBlockMapping.map_block 4 _ G _ _ _ M);apply and_intro;[apply here|].
 match goal with |-derives (?F::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 4 (storage(Succ(site P a))) G F) as m;pose proof (here K F) as z end.
 set (f:=fun i=>4+i).
 match goal with |-derives ?K _=>set (ctx:=K) end.
 pose proof (m _ D) as d;rewrite data_ren in d.
 assert (z':derives ctx (common (site (rename_parameters f P)(ren f a)) (Var 3)(Var 2)(Var 1)(Var 0))).
 {exact (eq_rect _ (fun x=>derives ctx (common x (Var 3)(Var 2)(Var 1)(Var 0))) z _ (site_ren P a f)). }
 pose proof (with_common ctx (rename_parameters f P) (ren f a) (Var 3)(Var 2)(Var 1)(Var 0) d z') as solved.
 assert (e:path (up 4 (site P a)) (Var 3)(Var 0)(up 4(a 4))(up 4(a 9))(up 4(a 10))(up 4(limit P a)) =
  path (site (rename_parameters f P)(ren f a)) (Var 3)(Var 0)((ren f a) 4)((ren f a) 9)((ren f a) 10)(limit (rename_parameters f P)(ren f a))).
 {unfold up,f;rewrite site_ren,limit_ren;reflexivity. }
 exact (eq_rect _ (derives ctx) solved _ (eq_sym e)).
Qed.
End ArithmeticSourceSubstitutionPrefixModels.
Print Assumptions ArithmeticSourceSubstitutionPrefixModels.construct.
