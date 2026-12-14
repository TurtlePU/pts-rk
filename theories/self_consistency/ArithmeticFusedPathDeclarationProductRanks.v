(** Sort and variable formation at any hidden-product descendant and the
    product constructor at its actual output. Numeric maxima always come
    from the same original product firing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticCapturedBinderRows ArithmeticFusedPathDeclarationProductSite ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedPathDeclarationVariableRank ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicReachedSort ArithmeticTypedSourceLeafPackets ArithmeticTypingContext
 ArithmeticProjectedBinderWeakening ArithmeticProductEndpointTyping ArithmeticSourceSubstitutionReadbackPrice ArithmeticAuxiliaryTypingConstructors
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticPairDeductions ArithmeticDiscreteOrder ArithmeticFactTransport
 ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPathDeclarationProductRanks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module D:=ArithmeticFusedPathDeclarationProductSite.ArithmeticFusedPathDeclarationProductSite. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation op:=ArithmeticCapturedBinderRows.row.
Local Abbreviation src:=ArithmeticFusedPathDeclarationProductSource.fields. Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation ext:=(binary GExtend). Local Abbreviation pi:=(binary TPi).
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.
Record resources G Q K N F T A budget v r:=Resources {
 ready:derives G(cfg Q F T A budget r); incl:derives G(inc Q(dst F T A)); paid:derives G(fund v(dst F T A)); qsize:derives G(bp Q v);
 compact:derives G(conditions K); ksize:derives G(bp K(ceil v)); normal:derives G(conditions N); credit:derives G(Le(iterate 1200 v)budget) }.
Arguments ready {G Q K N F T A budget v r} _. Arguments incl {G Q K N F T A budget v r} _. Arguments paid {G Q K N F T A budget v r} _.
Arguments qsize {G Q K N F T A budget v r} _. Arguments compact {G Q K N F T A budget v r} _. Arguments ksize {G Q K N F T A budget v r} _.
Arguments normal {G Q K N F T A budget v r} _. Arguments credit {G Q K N F T A budget v r} _.
Definition later G Q K N F T A budget v r J f (m:mv G J f)(b:resources G Q K N F T A budget v r):resources J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(rn f v)(ren f r).
Proof.
 constructor;[take m (ready b) ArithmeticFusedSymbolicOffsetSite.config_ren|take m (incl b) ArithmeticTypedSourceTransfer.includes_rename|take m (paid b) ArithmeticFusedPathDeclarationSquarePrice.radius_ren|
 take m (qsize b) ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|take m (compact b) conditions_rename|pose proof(m _ (ksize b))as p;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in p;exact p|
 take m (normal b) conditions_rename|pose proof(m _ (credit b))as p;cbn [rename_formula]in p;rewrite iterate_rename in p;exact p]. Qed.
Definition geometry G Q K N F T A budget v r s (b:resources G Q K N F T A budget v r)(st:derives G(D.state Q K N F v r s)):
 derives G(And(Le(s 1)(iterate 1200 v))(And(Le(s 10)(iterate 1200 v))(wf(dst F T A)(s 1)(s 10)))).
Proof.
 pose(occ:=and_left _ _ _ (and_right _ _ _ st)). pose(old:=and_left _ _ _ occ).
 pose(window:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st))))).
 pose(pt:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(typ:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pt))). pose(Z:=dst F T A).
 pose(qb:=and_right _ _ _ (qsize b)). pose(ns:=fun i=>ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing[Succ(s 1);s 2;s 5;srt(s 6)]i old).
 apply and_intro;[eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _ (ns 0))|eapply transitive;[exact qb|apply increasing]]|apply and_intro].
 - eapply ArithmeticFusedPathDeclarationProductWindow.tight;[exact window|eapply transitive;[exact(ns 1)|eapply transitive;[exact qb|apply increasing]]].
 - eapply ArithmeticTypingContext.typing_context;[exact(normal_model _ _ (and_left _ _ _ (and_right _ _ _ (ready b))))|exact typ].
Qed.
Definition leaf G Q K N F T A budget v r s (b:resources G Q K N F T A budget v r)(st:derives G(D.state Q K N F v r s)) (isvar:bool)a
 (shape:derives G(Eq(s 5)(if isvar then var a else srt a))):derives G(D.result F s).
Proof.
 pose(old:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ st))). pose(read:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))).
 pose(age:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(pt:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(box:=geometry _ _ _ _ _ _ _ _ _ _ _ b st). pose(Z:=dst F T A). pose(r0:=ready b). pose(mq:=and_left _ _ _ r0). pose(mz:=and_left _ _ _ (and_right _ _ _ r0)).
 destruct isvar.
 - eapply(ArithmeticFusedPathDeclarationVariableRank.outside G Q Z K v(s 1)(s 2)(s 3)(s 4)(s 10)(s 11)(s 5)a(s 6)(s 7)(s 8)(s 9)mq mz(compact b)(incl b)(qsize b)(ksize b)(paid b));
   [field box|field box|exact(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age)|field box|field(and_right _ _ _ pt)|field(and_right _ _ _ pt)|exact old|exact shape|exact read].
 - pose(end0:=ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ (compact b)read shape).
   eapply and_left;eapply(ArithmeticFusedPathDeclarationSortRanks.copy G Q Z v(s 1)(s 10)(Succ(s 1))(s 2)(s 5)a(srt(s 6))(s 9)mq mz(qsize b)(paid b));
   [field box|field box|field box|exact old|exact shape|exact end0].
Qed.
Definition fire G Q K N F T A budget v r s j U B a av b bv c cv ur dr dh br db na nb
 (sup:resources G Q K N F T A budget v r)(st:derives G(D.state Q K N F v r s))
 (source:derives G(src Q N j(Succ(s 1))(s 2)U B(srt(s 6))a av b bv c cv))
 (left:derives G(op K(s 1)(s 3)(s 4)U dr dh na))(right:derives G(op K(Succ(s 1))(Succ(s 3))ur B br db nb))
 (shape:derives G(Eq(s 9)(pi na nb)))(da:derives G(ty(dst F T A)(s 1)(s 10)na(srt a)))(dc:derives G(ty(dst F T A)(Succ(s 1))(ext(s 10)na)nb(srt b))):
 derives G(D.result F s).
Proof.
 pose(Z:=dst F T A). pose(mz:=and_left _ _ _ (and_right _ _ _ (ready sup))). pose(lim:=ksize sup).
 pose(box:=geometry _ _ _ _ _ _ _ _ _ _ _ sup st). pose(r0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))).
 pose(dt:=ArithmeticFusedPathDeclarationSortRanks.normal G K Z v(s 1)(s 3)(s 4)U dr dh na(compact sup)mz lim(paid sup)left).
 pose(bt:=ArithmeticFusedPathDeclarationSortRanks.normal G K Z v(Succ(s 1))(Succ(s 3))ur B br db nb(compact sup)mz lim(paid sup)right).
 pose(bb:=ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ r0)).
 assert(prodsize:derives G(Le(pi na nb)(iterate 1200 v)))by(eapply left_equality;[exact shape|eapply transitive;[exact bb|eapply transitive;[exact(and_right _ _ _ lim)|apply height_monotone;lia]]]).
 assert(num:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Natural[c;cv]))by field source.
 pose(code:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural[c;cv]0 num)).
 assert(cost:derives G(Le(iterate 256(iterate 1200 v))(iterate 3413 v)))by(rewrite <-iterate_add;apply height_monotone;lia).
 assert(value:derives G(ArithmeticProjectedBinderWeakening.typed Z(s 1)(s 10)(pi na nb)(srt c))).
 {eapply(ArithmeticProductEndpointTyping.product G Z(iterate 1200 v)(s 1)(s 10)na nb a av b bv c cv mz);
 [exact(transitive _ _ _ _ cost(and_left _ _ _ (paid sup)))|exact(transitive _ _ _ _ cost(and_right _ _ _ (paid sup)))|field box|field box|exact prodsize|
 eapply transitive;[exact code|eapply transitive;[exact(and_left _ _ _ (qsize sup))|apply increasing]]|apply and_intro;assumption|apply and_intro;assumption| | | |].
 all:eapply ArithmeticTypedSourceTransfer.numeric;[exact(incl sup)|field source]. }
 pose(out:=symmetry _ _ _ shape). pose(sort0:=symmetry _ _ _ (and_left _ _ _ source)). unfold D.result;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ value)];eqs.
Qed.
End ArithmeticFusedPathDeclarationProductRanks.
Print Assumptions ArithmeticFusedPathDeclarationProductRanks.leaf.
Print Assumptions ArithmeticFusedPathDeclarationProductRanks.fire.
