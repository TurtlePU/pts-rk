(** The returned declaration and the original inserted product have the
    same two numerical component grades. Weakening constructs the original
    product's grades at its shifted lookup in the shared source model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceTransfer ArithmeticLookupFunctionality
 ArithmeticTypingFunctionality ArithmeticNaturalFunctionality ArithmeticRankStampRequest ArithmeticRankedLookupInterfaces ArithmeticFreshProductGrades
 ArithmeticTypingOffsetParameters ArithmeticSelectedProductRoot ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarationTransport ArithmeticSelectedStampPrefixSupply
 ArithmeticFusedSelectedQueryLambda ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedQueryPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models. Local Abbreviation included:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation pi:=(binary TPi). Local Abbreviation env:=(binary GExtend). Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation look P D k t:=(ArithmeticCheckerFacts.fact (syntax_table P)(Succ(syntax_bound P)) Lookup [D;k;t]).
Local Abbreviation declared:=ArithmeticFusedSelectedQueryLambda.declaration. Local Abbreviation orig:=ArithmeticSelectedProductRoot.input.
Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx. Local Abbreviation base:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation root:=ArithmeticSelectedProductRoot.root.
Definition grade G P n D t a i b j (M:derives G(models P))(S:derives G(sorted P n D t a i))(T:derives G(sorted P n D t b j)):derives G(Eq i j).
Proof.
 pose (same:=ArithmeticTypingFunctionality.grade_unique G _ _ _ _ n D t a b (and_left _ _ _ M)(and_right _ _ _ M)(and_left _ _ _ S)(and_left _ _ _ T)).
 eapply (ArithmeticNaturalFunctionality.natural_unique G _ _ a i j);[eapply and_left;exact M|eapply and_right;exact S|].
 eapply ArithmeticFactTransport.transport;[|eapply and_right;exact T];split;[apply symmetry;exact same|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition same_lookup G P Q n D k A B U V a i b j c x e y
 (I:derives G(included P Q))(left:derives G(look P D k(pi A B)))(right:derives G(look Q D k(pi U V)))
 (lg:derives G(grades P n D A B a i b j))(rg:derives G(grades Q n D U V c x e y)):derives G(And(Eq i x)(Eq j y)).
Proof.
 pose (M:=and_left _ _ _ (and_right _ _ _ I));pose (lp:=ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup _ I left).
 pose (raised:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ I lg).
 pose (eq:=ArithmeticLookupFunctionality.lookup_unique G (syntax_bound Q)(syntax_table Q)D k(pi A B)(pi U V)(and_left _ _ _ M)lp right).
 pose (a0:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq);pose (b0:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq).
 apply and_intro;[eapply (grade G Q n D U)|eapply (grade G Q (Succ n)(env D U)V)];
 first [exact M|eapply and_left;exact rg|eapply and_right;exact rg|eapply ArithmeticRankStampRequest.transport;[apply eq_reflexivity|exact a0|eapply and_left;exact raised]|
 eapply ArithmeticRankStampRequest.transport;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact a0]|exact b0|eapply and_right;exact raised]].
Defined.
Definition at_root G F P n D U V a i b j c cv d x e y U' V'
 (I:derives G(included P (base F)))(L:derives G(declared P n D Zero(pi U V)))(A:derives G(grades P n D U V a i b j))
 (R:derives G(root F n D U' V' c cv d x e y)):derives G(And(Eq i x)(Eq j y)).
Proof. eapply same_lookup;[exact I|eapply and_right;exact L|eapply and_left;exact R|exact A|eapply and_left;do 2 eapply and_right;exact R]. Defined.
Theorem at_binder G P (p:fs) U V a i b j (M:derives G(conditions P))(typed:derives G(orig P p))
 (actual:derives G(declared P (Succ(p 0))(ctx p)Zero(pi U V)))(G0:derives G(grades P (Succ(p 0))(ctx p) U V a i b j)):
 derives G(And(Eq i(p 7))(Eq j(p 9))).
Proof.
 eapply (ArithmeticSelectedStampPrefixSupply.supply G P);[exact M|].
 intros J f S1 F m frame offsets _;pose (Y:=rename_parameters f P);pose (p0:=act f p).
 pose proof (m _ typed) as typ;rewrite ArithmeticSelectedProductRoot.input_ren in typ.
 pose (inc:=and_left _ _ _ (and_right _ _ _ offsets)).
 eapply (ArithmeticSelectedProductRoot.initialize J S1 F Y p0 _ frame typ).
 intros K z A B mz R.
 pose proof (mz _ inc) as incl;rewrite ArithmeticTypedSourceTransfer.includes_rename in incl.
 pose proof (mz _ (m _ actual)) as L;rewrite !ArithmeticFusedSelectedQueryLambda.declaration_ren in L.
 pose proof (mz _ (m _ G0)) as A0;rewrite !ArithmeticRankedLookupInterfaces.grades_ren in A0.
 unfold ctx,ArithmeticFreshProductGrades.decl in L,A0;repeat rewrite ArithmeticBinaryConstructors.binary_rename in L,A0.
 eapply (at_root K (ArithmeticTypingOffsetParameters.rename_parameters z F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B);[exact incl|exact L|exact A0|exact R].
Qed.
End ArithmeticFusedSelectedQueryPrices.
Print Assumptions ArithmeticFusedSelectedQueryPrices.at_binder.
