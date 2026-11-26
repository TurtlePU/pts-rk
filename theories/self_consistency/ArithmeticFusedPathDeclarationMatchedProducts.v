(** The source declaration and the replacement classifier at a retained
    cutoff have the same two component prices. Both come from transport
    of the literal product at the common root. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticRankedLookupInterfaces ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationRootProduct ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedPathDeclarationSelected
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticFixedOriginInterpretation ArithmeticTypedOffsetPrefix ArithmeticSelectedDeclarationTransport
 ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedSymbolicTargetWindow ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
Module ArithmeticFusedPathDeclarationMatchedProducts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module R:=ArithmeticFusedPathDeclarationRootProduct.ArithmeticFusedPathDeclarationRootProduct.
Module S:=ArithmeticFusedPathDeclarationSourcePrefix.ArithmeticFusedPathDeclarationSourcePrefix. Module M:=ArithmeticFusedPathDeclarationSelected.ArithmeticFusedPathDeclarationSelected.
Module P:=ArithmeticFusedPathDeclarationProductTransport.ArithmeticFusedPathDeclarationProductTransport.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation get Q C k U:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;U]).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let e:=constr:(and_right _ _ _ h)in field e].
Local Opaque iterate.
Definition target_size G Q F T A budget r C D (ready:derives G(cfg Q F T A budget r))(w:derives G(win(normal_bound Q)C D))(bc:derives G(Le C(normal_bound Q))):derives G(Le D(seed F)).
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))). pose(mf:=and_left _ _ _ alloc).
 assert(nv:derives G(Le(normal_bound Q)budget))by field ready.
 eapply transitive;[exact(ArithmeticFusedSymbolicTargetWindow.bound _ _ _ _ w bc)|eapply transitive;[apply(monotone 128);exact nv|]].
 eapply transitive;[apply(height_monotone 128 390);lia|eapply transitive;[field alloc|eapply transitive;[exact(ArithmeticTypingOffsetModels.source_scope_bound _ _ mf)|apply ArithmeticAdditionCancellation.extend_right]]].
Qed.
Definition couple G F n0 D0 k n C D Z A B U V L H a i b j (m:derives G(cond F))
 (depth:derives G(Eq(Add n0 k)n))(source:derives G(pre F n0 D0(Succ k)C))(target:derives G(pre F n0 D0 k D))
 (amount:derives G(Le(Succ k)(O.amount F)))(cs:derives G(Le C(seed F)))(ds:derives G(Le D(seed F)))
 (grade:derives G(ranks(src F)n0 D0 A B a i b j))(eq:derives G(Eq Z(pi A B)))
 (left:derives G(off F Zero(Succ k)Z(pi U V)))(right:derives G(off F Zero k Z(pi L H))):
 derives G(And(ranks(dst F)(Succ n)C U V a i b j)(ranks(dst F)n D L H a i b j)).
Proof.
 pose(deeper:=ArithmeticFusedSymbolicVariableDepth.lift G n0 k n(Succ k)(Succ n)depth(eq_reflexivity _ _)(eq_reflexivity _ _)).
 apply and_intro;eapply R.retime;[exact deeper| |exact depth|];eapply P.transport;[exact m|exact source|exact amount|exact cs|exact grade|
 |exact m|exact target|exact(ArithmeticCallBounds.forget_successor _ _ _ amount)|exact ds|exact grade|].
 - eapply ArithmeticFactTransport.transport;[|exact left];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact right];eqs.
Qed.
Definition comparison G F Q Y n C D U V L H a i b j c x d y ca u cb v
 (m:derives G(cond F))(mq:derives G(models Q))(my:derives G(models Y))
 (joint:derives G(And(ranks(dst F)(Succ n)C U V a i b j)(ranks(dst F)n D L H a i b j)))
 (original:derives G(ranks Q(Succ n)C U V c x d y))(operand:derives G(ranks Y n D L H ca u cb v)):derives G(And(Eq x u)(Eq y v)).
Proof.
 pose(md:=and_left _ _ _ (and_right _ _ _ (S.includes _ _ m))).
 pose(l:=R.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq md original(and_left _ _ _ joint)).
 pose(r:=R.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ md my(and_right _ _ _ joint)operand).
 apply and_intro;eapply transitivity;[exact(and_left _ _ _ l)|exact(and_left _ _ _ r)|exact(and_right _ _ _ l)|exact(and_right _ _ _ r)].
Qed.
Definition common G F n0 D0 k n C D Z A B U V L H g X (m:derives G(cond F))
 (depth:derives G(Eq(Add n0 k)n))(source:derives G(pre F n0 D0(Succ k)C))(target:derives G(pre F n0 D0 k D))
 (amount:derives G(Le(Succ k)(O.amount F)))(cs:derives G(Le C(seed F)))(ds:derives G(Le D(seed F)))
 (form:derives G(ty(src F)n0 D0 Z(srt g)))(normal:derives G(nf(src F)n0 Z))(eq:derives G(Eq Z(pi A B)))
 (left:derives G(off F Zero(Succ k)Z(pi U V)))(right:derives G(off F Zero k Z(pi L H)))
 (use:forall J f a i b j,mv G J f->derives J(And(ranks(dst(O.rename_parameters f F))(Succ(rn f n))(rn f C)(rn f U)(rn f V)a i b j)
 (ranks(dst(O.rename_parameters f F))(rn f n)(rn f D)(rn f L)(rn f H)a i b j))->derives J(rename_formula f X)):derives G X.
Proof.
 assert(np:derives G(nf(src F)n0(pi A B)))by(eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
 assert(tp:derives G(ty(src F)n0 D0(pi A B)(srt g)))by(eapply ArithmeticFactTransport.transport;[|exact form];eqs).
 eapply(R.members G(src F)n0 D0 A B(srt g)X(and_left _ _ _ (S.includes _ _ m))np tp).
 intros J f a i b j mv0 grades. pose proof(mv0 _ eq)as shape;cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 pose proof(mv0 _ left)as l;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in l.
 pose proof(mv0 _ right)as r;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in r.
 eapply(use J f a i b j mv0). eapply(couple J(O.rename_parameters f F)(rn f n0)(rn f D0)(rn f k)(rn f n)(rn f C)(rn f D)(rn f Z)(rn f A)(rn f B)(rn f U)(rn f V)(rn f L)(rn f H)a i b j);
 first[exact grades|exact shape|exact l|exact r|exact(mv0 _ depth)|exact(mv0 _ amount)|exact(mv0 _ cs)|exact(mv0 _ ds)|
 take mv0 m ArithmeticTypingOffsetSetup.conditions_rename|take mv0 source ArithmeticTypedOffsetPrefix.state_rename|take mv0 target ArithmeticTypedOffsetPrefix.state_rename].
Qed.
Theorem at_point G Q F T A budget r n k C D u Z U V L H P0 P1 a i b j c x d y
 (ready:derives G(cfg Q F T A budget r))(sc:derives G(Le C(normal_bound Q)))(w:derives G(win(normal_bound Q)C D))
 (pre0:derives G(S.state F(r 0)(r 1)k C n))(mark:derives G(M.tracked Q F(r 3)k C))(entry:derives G(pt Q F r n k C D u Z))
 (lookup:derives G(get Q C k(pi U V)))(product:derives G(Eq Z(pi L H)))
 (mp:derives G(models P0))(my:derives G(models P1))(one:derives G(ranks P0(Succ n)C U V a i b j))(two:derives G(ranks P1 n D L H c x d y)):
 derives G(And(Eq i x)(Eq j y)).
Proof.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(orig:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(base:=and_left _ _ _ (and_right _ _ _ orig)). pose(obs:=and_left _ _ _ entry).
 pose(left:=M.at_lookup _ _ _ _ _ _ _ mark lookup). pose(raw:=and_right _ _ _ (and_right _ _ _ obs)).
 assert(right:derives G(off F Zero k(r 3)(pi L H)))by(eapply ArithmeticFactTransport.transport;[|exact raw];eqs).
 pose(amount:=ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ ready(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;k;pi U V]1 lookup))).
 pose(cs:=S.room _ _ _ _ _ _ _ _ ready sc). pose(ds:=target_size _ _ _ _ _ _ _ _ _ ready w sc).
 eapply(P.reflect _ _ _ _ _ _ _ _ m right);intros J f A0 B0 move shape offa offb.
 pose proof(move _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose(m1:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rr)))).
 pose(base1:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rr))))))).
 pose proof(move _ (and_right _ _ _ pre0))as p1;change(derives J(rename_formula f(pre F(r 0)(r 1)(Succ k)C)))in p1;rewrite ArithmeticTypedOffsetPrefix.state_rename in p1.
 pose proof(move (pre F(r 0)(r 1)k D)(and_left _ _ _ obs))as p2;rewrite ArithmeticTypedOffsetPrefix.state_rename in p2.
 pose proof(move _ left)as l;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in l.
 pose proof(move _ right)as right1;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in right1.
 eapply(common J(O.rename_parameters f F)(rn f(r 0))(rn f(r 1))(rn f k)(rn f n)(rn f C)(rn f D)(rn f(r 3))A0 B0(rn f U)(rn f V)(rn f L)(rn f H)(rn f(r 7))_
 m1(move _ (and_left _ _ _ pre0))p1 p2(move _ amount)(move _ cs)(move _ ds)(and_left _ _ _ base1)(and_right _ _ _ base1)shape l right1).
 intros K g ca cv cb bv go joint. cbn[rename_formula].
 pose proof(go _ m1)as m2;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m2.
 pose proof(move _ one)as first;rewrite ArithmeticRankedLookupInterfaces.grades_ren in first. pose proof(move _ two)as second;rewrite ArithmeticRankedLookupInterfaces.grades_ren in second.
 pose proof(move _ mp)as mp1;rewrite ArithmeticTypedSourceTransfer.models_rename in mp1. pose proof(move _ my)as my1;rewrite ArithmeticTypedSourceTransfer.models_rename in my1.
 eapply(comparison K _ _ _ _ _ _ _ _ _ _ ca cv cb bv);[exact m2|take go mp1 ArithmeticTypedSourceTransfer.models_rename|take go my1 ArithmeticTypedSourceTransfer.models_rename|exact joint|
 take go first ArithmeticRankedLookupInterfaces.grades_ren|take go second ArithmeticRankedLookupInterfaces.grades_ren].
Qed.
End ArithmeticFusedPathDeclarationMatchedProducts.
Print Assumptions ArithmeticFusedPathDeclarationMatchedProducts.at_point.
