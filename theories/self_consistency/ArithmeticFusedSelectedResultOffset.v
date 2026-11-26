(** Transport the prices of a product occurring in a codomain. The
    insertion at cutoff zero is lifted across the actual outer domain,
    then lifted again inside the inner product for its second component. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetTransport ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticRankedProductOffset ArithmeticRankedLookupInterfaces
 ArithmeticSelectedDeclarationTransport ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationRootProduct
 ArithmeticFixedOriginInterpretation ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedResultOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed. Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation rn:=rename_term.
Local Ltac get h:=first [exact h|exact(and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h)in get v].
Theorem nested G F n D d E A B C U V W T a i b j (mf:derives G(cond F))(prefix:derives G(pre F n D d E))
 (room:derives G(Le d(O.amount F)))(size:derives G(Le E(seed F)))(domain:derives G(ty(src F)n D A T))
 (prior:derives G(ranks(src F)(Succ n)(xt D A)B C a i b j))(target:derives G(off F Zero d(pi A(pi B C))(pi U(pi V W)))):
 derives G(ranks(dst F)(Succ(Add n d))(xt E U)V W a i b j).
Proof.
 pose(kids:=ArithmeticFusedPathDeclarationProductTransport.children _ _ _ _ _ _ _ _ mf target).
 pose(inner:=ArithmeticFusedPathDeclarationProductTransport.children G F(Succ Zero)d B C V W mf(and_right _ _ _ kids)).
 eapply ex_elim;[exact(ArithmeticTypingOffsetReamount.construct _ _ _ mf room)|].
 match goal with |-derives (?H::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G H);pose(good:=and_right _ _ _ (here L H));pose(J:=H::L)end.
 pose(Y:=ArithmeticTypingOffsetReamount.at_amount(O.rename_parameters S F)(rn S d)(Var 0)).
 unfold shift_formula;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ domain)as da;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in da.
 pose proof(m _ prior)as ga;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in ga.
 pose proof(m _ prefix)as pr;rewrite ArithmeticTypedOffsetPrefix.state_rename in pr.
 pose(ctx:=ArithmeticTypingOffsetCarrier.typed_context _ Y(rn S n)(rn S D)(rn S A)(rn S T)good da).
 pose(deep:=ArithmeticTypingOffsetCarrier.typed_context _ Y(Succ(rn S n))(xt(rn S D)(rn S A))(rn S B)(unary TSort(rn S a))good(and_left _ _ _ (and_left _ _ _ ga))).
 pose(insertion:=ArithmeticTypedOffsetPrefix.realize _ Y(rn S n)(rn S D)(rn S E)good ctx pr(m _ size)).
 pose proof(m _ (and_left _ _ _ kids))as sh;rewrite ArithmeticTypingOffsetOrigin.offset_rename in sh.
 pose(under0:=ArithmeticTypingOffsetTransport.lift_insertion _ Y(rn S n)(rn S D)Zero(rn S E)(rn S A)(rn S U)good insertion deep sh).
 pose proof(m _ (and_left _ _ _ inner))as l;rewrite ArithmeticTypingOffsetOrigin.offset_rename in l.
 pose proof(m _ (and_right _ _ _ inner))as r;rewrite ArithmeticTypingOffsetOrigin.offset_rename in r.
 pose(row:=ArithmeticRankedProductOffset.components _ Y(Succ(rn S n))(xt(rn S D)(rn S A))(Succ Zero)(xt(rn S E)(rn S U))
 (rn S B)(rn S C)(rn S V)(rn S W)(rn S a)(rn S i)(rn S b)(rn S j)good under0 ga l r).
 eapply ArithmeticFusedPathDeclarationRootProduct.retime;[apply ArithmeticSuccessorDeductions.left_successor|exact row].
Qed.
End ArithmeticFusedSelectedResultOffset.
Print Assumptions ArithmeticFusedSelectedResultOffset.nested.
