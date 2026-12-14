(** A selected operator's query prices the original, unshifted domain.
    Its full product formation rule uses exactly the requested pair, at
    the original binder depth and environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticDomainSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticBetaProductTyping ArithmeticTypedSourceProductTyping ArithmeticFreshProductGrades ArithmeticRankStampRequest ArithmeticCapturedBetaEndpoint ArithmeticRankedLookupInterfaces ArithmeticSelectedProductRoot
 ArithmeticFusedSelectedQueryLambda ArithmeticFusedSelectedQueryDomain ArithmeticFusedSelectedQueryPrices ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedSelectedQueryFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation env:=(binary GExtend). Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation declared:=ArithmeticFusedSelectedQueryLambda.declaration. Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components.
Local Abbreviation orig:=ArithmeticSelectedProductRoot.input.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Definition fields (n D A B c cv a i b j:term) k:=match k with 0=>n|1=>D|2=>A|3=>B|4=>c|5=>cv|6=>a|7=>i|8=>b|_=>j end.
Definition prices G P n D A B cv a u b v i j (H:derives G(comp P n D A B cv a u b v))(E:derives G(And(Eq i u)(Eq j v))):
 derives G(comp P n D A B cv a i b j).
Proof.
 pose (l:=symmetry _ _ _ (and_left _ _ _ E));pose (r:=symmetry _ _ _ (and_right _ _ _ E)).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact H]|apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact H]|apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;do 2 eapply and_right;exact H]|do 3 eapply and_right;exact H]]];
 repeat first [split|exact tt|apply eq_reflexivity|exact l|exact r|apply successor;exact l].
Defined.
Definition at_product G P n D A B c cv U V a i b j result
 (M:derives G(conditions P))(N:derives G(norm P n(pi A B)))(T:derives G(sorted P n D(pi A B)c cv))
 (L:derives G(declared P (Succ n)(env D(pi A B))Zero(pi U V)))
 (S:derives G(grades P (Succ n)(env D(pi A B))U V a i b j))
 (go:forall J f sa sb,mv G J f->derives J(comp (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f B)(rn f cv)sa(rn f i)sb(rn f j))->derives J(rename_formula f result)):derives G result.
Proof.
 eapply (ArithmeticBetaProductTyping.at_sort G P n D A B (unary TSort c)c cv result M N (and_left _ _ _ T)(eq_reflexivity _ _)(and_right _ _ _ T)).
 intros J f sa u sb v m H;pose (P0:=rename_parameters f P);pose (w:=fields (rn f n)(rn f D)(rn f A)(rn f B)(rn f c)(rn f cv)sa u sb v).
 pose proof (m _ M) as MM;rewrite conditions_rename in MM.
 pose proof (m _ N) as NN;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in NN.
 pose proof (m _ T) as TT;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in TT.
 pose proof (m _ L) as LL;rewrite ArithmeticFusedSelectedQueryLambda.declaration_ren,!ArithmeticBinaryConstructors.binary_rename in LL.
 pose proof (m _ S) as SS;rewrite ArithmeticRankedLookupInterfaces.grades_ren,!ArithmeticBinaryConstructors.binary_rename in SS.
 assert (typed:derives J(orig P0 w)).
 { apply and_intro;[exact NN|apply and_intro;[exact TT|apply and_intro;apply and_intro;field H]]. }
 eapply (go J f sa sb m);eapply prices;[exact H|].
 exact (ArithmeticFusedSelectedQueryPrices.at_binder J P0 w (rn f U)(rn f V)(rn f a)(rn f i)(rn f b)(rn f j) MM typed LL SS).
Defined.
Theorem at_declaration G P n D old c cv U V a i b j result
 (M:derives G(conditions P))(N:derives G(norm P n old))(T:derives G(sorted P n D old c cv))
 (L:derives G(declared P (Succ n)(env D old)Zero(pi U V)))(S:derives G(grades P (Succ n)(env D old)U V a i b j))
 (go:forall J f A B sa sb,mv G J f->derives J(Eq(rn f old)(pi A B))->
  derives J(comp (rename_parameters f P)(rn f n)(rn f D) A B (rn f cv)sa(rn f i)sb(rn f j))->derives J(rename_formula f result)):derives G result.
Proof.
 eapply (ArithmeticFusedSelectedQueryDomain.from_lookup G P n D old U V result M L).
 intros J f A B m eq _ _;pose (Y:=rename_parameters f P);pose (n0:=rn f n);pose (D0:=rn f D).
 pose proof (m _ M) as mm;rewrite conditions_rename in mm.
 pose proof (m _ N) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 pose proof (m _ T) as tt;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in tt.
 pose proof (m _ L) as ll;rewrite ArithmeticFusedSelectedQueryLambda.declaration_ren,!ArithmeticBinaryConstructors.binary_rename in ll.
 pose proof (m _ S) as ss;rewrite ArithmeticRankedLookupInterfaces.grades_ren,!ArithmeticBinaryConstructors.binary_rename in ss.
 pose (ee:=ArithmeticBinaryConstructors.binary_equal J GExtend D0 (rn f old) D0 (pi A B)(eq_reflexivity _ _)eq).
 eapply (at_product J Y n0 D0 A B (rn f c)(rn f cv)(rn f U)(rn f V)(rn f a)(rn f i)(rn f b)(rn f j) _ mm).
 - eapply ArithmeticFactTransport.transport;[|exact nn];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|exact eq].
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact tt];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|exact eq]|eapply and_right;exact tt].
 - apply and_intro;[eapply and_left;exact ll|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact ll];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|exact ee]].
 - apply and_intro;eapply ArithmeticRankStampRequest.transport;[exact ee|apply eq_reflexivity|eapply and_left;exact ss|
     apply ArithmeticBinaryConstructors.binary_equal;[exact ee|apply eq_reflexivity]|apply eq_reflexivity|eapply and_right;exact ss].
 - intros K z sa sb mz formed;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose proof (mz _ eq) as same;cbn [rename_formula] in same;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in same.
   unfold Y,n0,D0 in formed;rewrite !rename_term_comp,ArithmeticCapturedBetaEndpoint.model_comp in formed.
   eapply (go K (fun k=>z(f k))(rn z A)(rn z B) sa sb (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mz) same).
   exact formed.
Qed.
End ArithmeticFusedSelectedQueryFormation.
Print Assumptions ArithmeticFusedSelectedQueryFormation.at_declaration.
