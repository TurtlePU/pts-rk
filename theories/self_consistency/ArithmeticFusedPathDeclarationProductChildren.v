(** Both formation premises of a hidden product are consumed at the same
    original predecessor. The codomain uses the valuation constructed
    by the normalized domain and the literal lifted substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedPathDeclarationProductSite ArithmeticFusedPathDeclarationProductClock ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticTypingOffsetParameters ArithmeticTypedSourcePackets ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticCallBounds
 ArithmeticFiniteSetActions ArithmeticAuxiliaryTypingConstructors ArithmeticTypingRowDescent ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPathDeclarationProductChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module D:=ArithmeticFusedPathDeclarationProductSite.ArithmeticFusedPathDeclarationProductSite. Module H:=ArithmeticFusedPathDeclarationProductClock.ArithmeticFusedPathDeclarationProductClock.
Module R:=ArithmeticFusedPathDeclarationProductRanks.ArithmeticFusedPathDeclarationProductRanks. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation src:=ArithmeticFusedPathDeclarationProductSource.fields.
Local Abbreviation op:=ArithmeticCapturedBinderRows.row. Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let x:=fresh in pose proof(m _ h)as x;rewrite law in x;exact x.
Local Opaque iterate.
Definition at_clock flag G Q K N F T A budget v r j n k C D0 u B b br db nb
 (sup:R.resources G Q K N F T A budget v r)(ih:derives G(H.grow flag Q K N F v r j))(keep:H.witness flag G r B)
 (fit:derives G(Le j(low Q)))(old:derives G(occ Q j(Succ n)C B(srt b)))(norm:derives G(nf N(Succ n)B))
 (read:derives G(op K n k u B br db nb))(window:derives G(win(ceil v)C D0))(depth:derives G(dep(r 0)k n))
 (point:derives G(ev Q F r n k C D0 u)):derives G(ty(dst F T A)n D0 nb(srt b)).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact point|];intros J g V m site.
 pose(s:=D.slots(rn g j)(rn g n)(rn g C)(rn g k)(rn g u)(rn g B)(rn g b)(rn g br)(rn g db)(rn g nb)(rn g D0)V).
 pose(basis:=R.later _ _ _ _ _ _ _ _ _ _ _ _ m sup).
 rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 eapply(H.guse flag J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g v)(ren g r)(rn g j)s).
 - take m ih (H.grow_ren flag).
 - apply eq_reflexivity.
 - exact(R.qsize basis).
 - exact(R.ksize basis).
 - unfold D.state;cbn [s D.slots nth];apply and_intro;[exact(m _ fit)|];apply and_intro.
   + pose proof(m _ old)as h;rewrite ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
   + apply and_intro;[take m norm ArithmeticHereditaryNormalSyntax.normal_rename|];apply and_intro;[take m read ArithmeticCapturedBinderRows.row_ren|];apply and_intro;
     [pose proof(m _ window)as w;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in w;exact w|apply and_intro;[exact(m _ depth)|exact site]].
 - unfold H.witness in *;destruct flag;[take m keep ArithmeticFiniteSetActions.member_rename|exact tt].
Qed.
Definition local G Q K N F T A v r j t:=forall n k C D0 u g raw script z,
 derives G(Le j(low Q))->derives G(occ Q j(Succ n)C t(srt g))->derives G(nf N(Succ n)t)->
 derives G(op K n k u t raw script z)->derives G(win(ceil v)C D0)->derives G(dep(r 0)k n)->
 derives G(ev Q F r n k C D0 u)->derives G(ty(dst F T A)n D0 z(srt g)).
Definition at_children G Q K N F T A budget v r s j U B a av b bv c cv ur dr dh br db na nb
 (sup:R.resources G Q K N F T A budget v r)(atU:local G Q K N F T A v r j U)(atB:local G Q K N F T A v r j B)(st:derives G(D.state Q K N F v r s))
 (fit:derives G(Le(Succ j)(low Q)))(source:derives G(src Q N j(Succ(s 1))(s 2)U B(srt(s 6))a av b bv c cv))
 (shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;s 4;ur]))
 (left:derives G(op K(s 1)(s 3)(s 4)U dr dh na))(right:derives G(op K(Succ(s 1))(Succ(s 3))ur B br db nb))
 (shape:derives G(Eq(s 9)(pi na nb))):derives G(D.result F s).
Proof.
 pose(fit0:=ArithmeticCallBounds.forget_successor _ _ _ fit).
 assert(da:derives G(ty(dst F T A)(s 1)(s 10)na(srt a))).
 { eapply(atU (s 1)(s 3)(s 2)(s 10)(s 4)a dr dh na fit0);
  [field source|field source|exact left|field st|field st|eapply ArithmeticFusedSymbolicOffsetEvidence.pack;field st]. }
 assert(gc:derives G(occ Q j(Succ(Succ(s 1)))(xt(s 2)U)B(srt b)))by field source.
 pose(size:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing[Succ(Succ(s 1));xt(s 2)U;B;srt b]1(and_left _ _ _ gc)).
 pose(fitC:=transitive _ _ _ _ size(transitive _ _ _ _ (and_right _ _ _ (R.qsize sup))(increasing 1150 G v))).
 assert(age:derives G(dep(r 0)(s 3)(s 1)))by field st.
 assert(next:derives G(And(win(ceil v)(xt(s 2)U)(xt(s 10)na))(ev Q F r(Succ(s 1))(Succ(s 3))(xt(s 2)U)(xt(s 10)na)ur))).
 {eapply(ArithmeticFusedPathDeclarationProductWindow.extend G Q K F T A budget v r(s 1)(s 3)(s 2)(s 10)(s 4)U(s 11)dr dh na ur a av (R.ready sup)(R.paid sup)(R.incl sup)(R.compact sup)(R.ksize sup)(R.credit sup)age);
 [field st|exact fitC|field st|exact left|exact shift|exact da|field source]. }
 assert(dc:derives G(ty(dst F T A)(Succ(s 1))(xt(s 10)na)nb(srt b))).
 {eapply(atB(Succ(s 1))(Succ(s 3))(xt(s 2)U)(xt(s 10)na)ur b br db nb fit0 gc);
 [field source|exact right|field next|eapply ArithmeticFusedSymbolicVariableDepth.lift;[exact age|apply eq_reflexivity|apply eq_reflexivity]|field next]. }
 exact(R.fire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sup st source left right shape da dc).
Qed.
Definition guarded flag G Q K N F T A budget v r s j U B a av b bv c cv ur dr dh br db na nb
 (sup:R.resources G Q K N F T A budget v r)(ih:derives G(H.grow flag Q K N F v r j))(keptU:H.witness flag G r U)(keptB:H.witness flag G r B)(st:derives G(D.state Q K N F v r s))
 (fit:derives G(Le(Succ j)(low Q)))(source:derives G(src Q N j(Succ(s 1))(s 2)U B(srt(s 6))a av b bv c cv))
 (shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;s 4;ur]))
 (left:derives G(op K(s 1)(s 3)(s 4)U dr dh na))(right:derives G(op K(Succ(s 1))(Succ(s 3))ur B br db nb))
 (shape:derives G(Eq(s 9)(pi na nb))):derives G(D.result F s).
Proof.
 eapply(at_children G Q K N F T A budget v r s j U B a av b bv c cv ur dr dh br db na nb sup);[| |exact st|exact fit|exact source|exact shift|exact left|exact right|exact shape].
 - intros n k C D0 u g raw script z;exact(at_clock flag G Q K N F T A budget v r j n k C D0 u U g raw script z sup ih keptU).
 - intros n k C D0 u g raw script z;exact(at_clock flag G Q K N F T A budget v r j n k C D0 u B g raw script z sup ih keptB).
Qed.
Definition children G Q K N F T A budget v r s j U B a av b bv c cv ur dr dh br db na nb
 (sup:R.resources G Q K N F T A budget v r)(ih:derives G(H.row Q K N F v r j))(st:derives G(D.state Q K N F v r s))
 (fit:derives G(Le(Succ j)(low Q)))(source:derives G(src Q N j(Succ(s 1))(s 2)U B(srt(s 6))a av b bv c cv))
 (shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;s 4;ur]))
 (left:derives G(op K(s 1)(s 3)(s 4)U dr dh na))(right:derives G(op K(Succ(s 1))(Succ(s 3))ur B br db nb))
 (shape:derives G(Eq(s 9)(pi na nb))):derives G(D.result F s).
Proof. exact(guarded false G Q K N F T A budget v r s j U B a av b bv c cv ur dr dh br db na nb sup ih tt tt st fit source shift left right shape). Qed.
End ArithmeticFusedPathDeclarationProductChildren.
Print Assumptions ArithmeticFusedPathDeclarationProductChildren.children.
