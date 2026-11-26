(** The two nested prices at the captured physical declaration coincide
    in the original and replacement contexts. The reached worker supplies
    both offset prefixes and the common original formation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticRankedLookupInterfaces ArithmeticFactTransport ArithmeticLookupFunctionality
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationSelectedProduct ArithmeticFusedPathDeclarationHead
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationLookupProvider ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticFusedSelectedResultComparison ArithmeticCallBounds
 ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedResultPoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module P:=ArithmeticFusedPathDeclarationSelectedProduct.ArithmeticFusedPathDeclarationSelectedProduct.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation image:=ArithmeticFusedSelectedResultComparison.image. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation get Q C k U:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;U]). Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Local Ltac lift m h law:=let z:=fresh in pose proof(m _ h)as z;rewrite law in z;exact z.
Definition at_inputs G F n0 D0 k n C D Z Y A B E U V W g gv P0 Q0 a x b y c i d j
 (in0:P.inputs G F n0 D0 k n C D Z Y A(pi B E)g gv)(left:derives G(get(dst F)C k(pi U(pi V W))))
 (mp:derives G(models P0))(mq:derives G(models Q0))(one:derives G(ranks P0(Succ(Succ n))(xt C U)V W a x b y))
 (two:derives G(ranks Q0(Succ n)(xt D A)B E c i d j)):derives G(And(Eq x i)(Eq y j)).
Proof.
 destruct in0 as [mf depth prefix0 prefix1 amount csize dsize form norm _ lk s0 s1].
 pose(md:=ArithmeticFusedPathDeclarationSourcePrefix.ArithmeticFusedPathDeclarationSourcePrefix.includes G F mf).
 pose(mm:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ md))).
 pose(ey:=ArithmeticLookupFunctionality.lookup_unique G _ _ C k Y(pi U(pi V W))mm lk left).
 assert(s:derives G(off F Zero(Succ k)Z(pi U(pi V W))))by(eapply ArithmeticFactTransport.transport;[|exact s0];eqs).
 assert(im0:derives G(image F n0 D0 Z(Succ k)(Succ n)C U V W)).
 {apply and_intro;[exact(ArithmeticFusedSymbolicVariableDepth.lift G n0 k n(Succ k)(Succ n)depth(eq_reflexivity _ _)(eq_reflexivity _ _))|];repeat first[assumption|apply and_intro]. }
 assert(im1:derives G(image F n0 D0 Z k n D A B E)).
 {repeat first[assumption|apply ArithmeticCallBounds.forget_successor;exact amount|apply and_intro]. }
 exact(ArithmeticFusedSelectedResultComparison.compare G F P0 Q0 n0 D0 Z(unary TSort g)(Succ k)(Succ n)C U V W k n D A B E a x b y c i d j mf mp mq im0 im1 norm form one two).
Qed.
Theorem physical G Q F T Daux v r p q root s D C V0 A B E U V W P0 Q0 a x b y c i z j
 (base:H.basis G Q F T Daux(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(shape:derives G(Eq V0(pi A(pi B E))))
 (left:derives G(get(dst F)(s 1)(s 2)(pi U(pi V W))))(mp:derives G(models P0))(mq:derives G(models Q0))
 (one:derives G(ranks P0(Succ(Succ(s 0)))(xt(s 1)U)V W a x b y))(two:derives G(ranks Q0(Succ(s 0))(xt D A)B E c i z j)):derives G(And(Eq x i)(Eq y j)).
Proof.
 eapply(ArithmeticFusedPathDeclarationLookupProvider.provide _ _ _ _ _ _ _ _ _ _ _ _ _ _ base);intros J f X Y m mx size lk offset.
 pose(bas:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in bas.
 pose proof(m _ shape)as eq0;cbn [rename_formula] in eq0;rewrite !ArithmeticBinaryConstructors.binary_rename in eq0.
 pose(info:=P.inputs_at_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bas ltac:(lift m point ArithmeticFusedSymbolicOffsetEvidence.point_ren)eq0 mx size lk offset).
 pose proof(m _ left)as gl;rewrite fact_rename in gl;cbn [map] in gl;rewrite !ArithmeticBinaryConstructors.binary_rename in gl.
 pose proof(m _ one)as og;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in og.
 pose proof(m _ two)as tg;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in tg.
 exact(at_inputs J (O.rename_parameters f F)_ _ _ _ _ _ _ Y(rn f A)(rn f B)(rn f E)(rn f U)(rn f V)(rn f W)_ _(rename_parameters f P0)(rename_parameters f Q0)
 (rn f a)(rn f x)(rn f b)(rn f y)(rn f c)(rn f i)(rn f z)(rn f j)info gl ltac:(lift m mp ArithmeticTypedSourceTransfer.models_rename)ltac:(lift m mq ArithmeticTypedSourceTransfer.models_rename)og tg).
Qed.
End ArithmeticFusedSelectedResultPoint.
Print Assumptions ArithmeticFusedSelectedResultPoint.physical.
