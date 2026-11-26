(** Recover one formation of the nested product in the authentic source
    declaration. Its grades can then price every physical offset image. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticFactTransport
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetParameters ArithmeticRankedLookupInterfaces ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationRootProduct
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedSelectedResultDeclaration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition shape G F k d Z U V W out (M:derives G(cond F))(image:derives G(off F k d Z(pi U(pi V W))))
 (go:forall J f A B C,mv G J f->derives J(Eq(rn f Z)(pi A(pi B C)))->derives J(rename_formula f out)):derives G out.
Proof.
 eapply(ArithmeticFusedPathDeclarationProductTransport.reflect G F k d Z U(pi V W)out M image);intros J f A T m e _ inner.
 rewrite ArithmeticBinaryConstructors.binary_rename in inner. pose proof(m _ M)as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 eapply(ArithmeticFusedPathDeclarationProductTransport.reflect J(O.rename_parameters f F)(Succ(rn f k))(rn f d)T(rn f V)(rn f W)(rename_formula f out)mm inner).
 intros K g B C more de _ _;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ e)as ee;cbn [rename_formula] in ee;rewrite rename_term_comp,ArithmeticBinaryConstructors.binary_rename in ee.
 eapply(go K _ (rn g A)B C(join _ _ _ _ _ m more));eapply transitivity;[exact ee|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact de]].
Qed.
Definition members G P n D Z T A B C out (M:derives G(models P))(normal:derives G(nf P n Z))(typed:derives G(ty P n D Z T))(e:derives G(Eq Z(pi A(pi B C))))
 (go:forall K f g a i b j,mv G K f->derives K(ty(rename_parameters f P)(rn f n)(rn f D)(rn f A)(srt g))->
 derives K(ranks(rename_parameters f P)(Succ(rn f n))(xt(rn f D)(rn f A))(rn f B)(rn f C)a i b j)->derives K(rename_formula f out)):derives G out.
Proof.
 assert(ns:derives G(nf P n(pi A(pi B C))))by(eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
 assert(ts:derives G(ty P n D(pi A(pi B C))T))by(eapply ArithmeticFactTransport.transport;[|exact typed];eqs).
 pose(mn:=and_right _ _ _ M).
 pose(kids:=ArithmeticNormalViews.node_children _ ArithmeticBinaryConstructors.PiNode _ _ _ _ _ _ _ _ mn
 (ArithmeticNormalAtomicView.normal_atomic _ TPi _ _ _ _ _ _ _ ltac:(discriminate)mn ns)).
 pose(child:=and_right _ _ _ kids).
 eapply(ArithmeticFusedPathDeclarationRootProduct.members G P n D A(pi B C)T out M ns ts);intros J f sa ia sb ib m outer.
 rewrite ArithmeticBinaryConstructors.binary_rename in outer. pose(anchor:=and_left _ _ _ (and_left _ _ _ outer)). pose(body:=and_left _ _ _ (and_right _ _ _ outer)).
 pose proof(m (nf P(Succ n)(pi B C))child)as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nn.
 pose proof(m _ M)as mm;rewrite ArithmeticTypedSourceTransfer.models_rename in mm.
 eapply(ArithmeticFusedPathDeclarationRootProduct.members J(rename_parameters f P)(Succ(rn f n))(xt(rn f D)(rn f A))(rn f B)(rn f C)(srt sb)(rename_formula f out)mm nn body).
 intros K g a i b j more inner;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ anchor)as tf;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in tf;repeat rewrite rename_term_comp in tf.
 rewrite ArithmeticBinaryConstructors.binary_rename in inner;cbn [rename_term] in inner;repeat rewrite rename_term_comp in inner.
 assert(ep:rename_parameters g(rename_parameters f P)=rename_parameters(fun x=>g(f x))P).
 {unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply rename_term_comp. }
 rewrite ep in tf,inner. exact(go K _ (rn g sa)a i b j(join _ _ _ _ _ m more)tf inner).
Qed.
End ArithmeticFusedSelectedResultDeclaration.
Print Assumptions ArithmeticFusedSelectedResultDeclaration.shape.
Print Assumptions ArithmeticFusedSelectedResultDeclaration.members.
