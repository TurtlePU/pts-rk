(** Apply the bounded hidden-product induction to all three original
    sorted premises of a physical application. The hidden classifiers
    and the observed application result can use different observers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedPathDeclarationProductSite ArithmeticFusedPathDeclarationProductClock ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationProductChildren ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticTypingOffsetParameters ArithmeticTypedSourcePackets ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticCallBounds
 ArithmeticFusedPathDeclarationProductInduction ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationHiddenRank
 ArithmeticFusedPathDeclarationNeutralVariables ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicSortedChildren
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedCompactVariableOrigin ArithmeticAuxiliaryTypingConstructors ArithmeticTypingRowDescent ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPathDeclarationProductFormation.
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
Module I:=ArithmeticFusedPathDeclarationProductInduction.ArithmeticFusedPathDeclarationProductInduction. Module B:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module S:=ArithmeticFusedPathDeclarationSortRanks.ArithmeticFusedPathDeclarationSortRanks. Module A0:=ArithmeticFusedPathDeclarationApplicationSource.ArithmeticFusedPathDeclarationApplicationSource.
Module V:=ArithmeticFusedPathDeclarationNeutralVariables.ArithmeticFusedPathDeclarationNeutralVariables.
Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation pts:=ArithmeticFusedSymbolicRecursiveTyping.source.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Opaque iterate.
Definition at_evidence G Q K N F T A budget v r j n k C D0 u B b br db nb
 (sup:R.resources G Q K N F T A budget v r)(go:I.applications G Q K N F v r)
 (fit:derives G(Le j(low Q)))(old:derives G(occ Q j(Succ n)C B(srt b)))(norm:derives G(nf N(Succ n)B))
 (read:derives G(op K n k u B br db nb))(window:derives G(win(ceil v)C D0))(depth:derives G(dep(r 0)k n))
 (point:derives G(ev Q F r n k C D0 u)):derives G(ty(dst F T A)n D0 nb(srt b)).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact point|];intros J g V m site.
 pose(s:=D.slots(rn g j)(rn g n)(rn g C)(rn g k)(rn g u)(rn g B)(rn g b)(rn g br)(rn g db)(rn g nb)(rn g D0)V).
 pose(basis:=R.later _ _ _ _ _ _ _ _ _ _ _ _ m sup).
 rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 eapply(I.subtree _ _ _ _ _ _ _ _ _ _ s basis (I.later _ _ _ _ _ _ _ _ _ m go));unfold D.state;cbn [s D.slots nth];apply and_intro;[exact(m _ fit)|];apply and_intro.
   + pose proof(m _ old)as h;rewrite ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
   + apply and_intro;[take m norm ArithmeticHereditaryNormalSyntax.normal_rename|];apply and_intro;[take m read ArithmeticCapturedBinderRows.row_ren|];apply and_intro;
     [pose proof(m _ window)as w;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in w;exact w|apply and_intro;[exact(m _ depth)|exact site]].
Qed.
Definition compact_source G Q v (size:derives G(bp Q v)):derives G(bp Q(ceil v)).
Proof. apply and_intro;eapply transitive;[exact(and_left _ _ _ size)|apply increasing|exact(and_right _ _ _ size)|apply increasing]. Qed.
Definition local_site G Q K N F T A budget v r p q root s D0 C j t grade raw script z
 (b:B.basis G Q F T A budget v r p q root s D0 C)(solve:ArithmeticFusedPathDeclarationProductChildren.local G Q K N F T A v r j t)
 (fit:derives G(Le j(low Q)))(old:derives G(occ Q j(Succ(s 0))(s 1)t(srt grade)))(norm:derives G(nf N(Succ(s 0))t))
 (read:derives G(op K(s 0)(s 2)(s 3)t raw script z)):derives G(ty(dst F T A)(s 0)D0 z(srt grade)).
Proof.
 pose(hit:=and_left _ _ _ (and_right _ _ _ (B.physical b))). pose(st:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ (B.ready b)(B.frame b)(B.start b) hit).
 pose(w:=S.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ b). pose(lim:=S.dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ b).
 eapply(solve(s 0)(s 2)(s 1)D0(s 3)grade raw script z fit old norm read);
 [apply ArithmeticFusedSymbolicTargetWindow.initial;field lim|field st|exact(imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ st))w)].
Qed.
Definition at_site G Q K N F T A budget v r p q root s D0 C j t grade raw script z
 (b:B.basis G Q F T A budget v r p q root s D0 C)(sup:R.resources G Q K N F T A budget v r)(go:I.applications G Q K N F v r)
 (fit:derives G(Le j(low Q)))(old:derives G(occ Q j(Succ(s 0))(s 1)t(srt grade)))(norm:derives G(nf N(Succ(s 0))t))
 (read:derives G(op K(s 0)(s 2)(s 3)t raw script z)):derives G(ty(dst F T A)(s 0)D0 z(srt grade)).
Proof. eapply(local_site G Q K N F T A budget v r p q root s D0 C j t grade raw script z b);[|exact fit|exact old|exact norm|exact read].
 intros n k D1 E u a x h y;exact(at_evidence G Q K N F T A budget v r j n k D1 E u t a x h y sup go).
Qed.
Definition resources G Q K N F T A budget v r p q root s D0 C
 (b:B.basis G Q F T A budget v r p q root s D0 C)(credit:derives G(Le(iterate 1200 v)budget))(mk:derives G(conditions K))
 (size:derives G(bp K(ceil v)))(mn:derives G(conditions N)):R.resources G Q K N F T A budget v r.
Proof. constructor;[exact(B.ready b)|exact(B.inside b)|exact(B.funds b)|exact(B.small b)|exact mk|exact size|exact mn|exact credit]. Qed.
Definition solved G Q K N F T A budget v r p q root s D0 C j f arg U B0 c cv d dv x h script ur dr dh na br db nb
 (b:B.basis G Q F T A budget v r p q root s D0 C)(sup:R.resources G Q K N F T A budget v r)
 (domain:ArithmeticFusedPathDeclarationProductChildren.local G Q K N F T A v r j U)(body:ArithmeticFusedPathDeclarationProductChildren.local G Q K N F T A v r j B0)
 (result:ArithmeticFusedPathDeclarationProductChildren.local G Q Q Q F T A v r j(s 5))(fit:derives G(Le j(low Q)))
 (orig:derives G(A0.fields Q j(Succ(s 0))(s 1)f arg(s 5)U B0 c cv d dv x h script))
 (du:derives G(nf N(Succ(s 0))U))(bn:derives G(nf N(Succ(Succ(s 0)))B0))
 (left:derives G(op K(s 0)(s 2)(s 3)U dr dh na))(shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;s 3;ur]))
 (right:derives G(op K(Succ(s 0))(Succ(s 2))ur B0 br db nb)):derives G(V.ranks(dst F T A)(s 0)D0 na nb(s 11)c d).
Proof.
 
 assert(tu:derives G(ty(dst F T A)(s 0)D0 na(srt c)))by(eapply(local_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b domain fit);[field orig|exact du|exact left]).
 pose(box:=S.dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ b). pose(window:=ArithmeticFusedSymbolicTargetWindow.initial G(ceil v)(s 1)D0(and_right _ _ _ box)).
 pose(hit:=and_left _ _ _ (and_right _ _ _ (B.physical b))). pose(st:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ (B.ready b)(B.frame b)(B.start b) hit).
 assert(eb:derives G(ev Q F r(Succ(s 0))(Succ(s 2))(xt(s 1)U)(xt D0 na)ur)).
 {eapply(ArithmeticFusedPathDeclarationHiddenRank.extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b(R.credit sup)(R.compact sup)(R.ksize sup)left shift tu);field orig. }
 assert(tyB:derives G(ty(dst F T A)(Succ(s 0))(xt D0 na)nb(srt d))).
 {eapply(body(Succ(s 0))(Succ(s 2))(xt(s 1)U)(xt D0 na)ur d br db nb fit);
 [field orig|exact bn|exact right|eapply ArithmeticFusedSymbolicSortedChildren.extend_window;[exact window|eapply transitive;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ left))|exact(and_right _ _ _ (R.ksize sup))]]|
 eapply ArithmeticFusedSymbolicVariableDepth.lift;[field st|apply eq_reflexivity|apply eq_reflexivity]|exact eb]. }
 apply and_intro;[exact tu|apply and_intro;[exact tyB|]].
 pose(cls:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ orig))))).
 pose(phys:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (B.physical b))))))).
 eapply(local_site G Q Q Q F T A budget v r p q root s D0 C j(s 5)d(s 9)(s 10)(s 11)b result fit);
 [apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ cls))|exact(and_right _ _ _ cls)]|exact(and_right _ _ _ (and_left _ _ _ cls))|exact phys].
Qed.
Definition formed_at G Q K N F T A budget v r p q root s D0 C j f arg U B0 c cv d dv x h script ur dr dh na br db nb
 (b:B.basis G Q F T A budget v r p q root s D0 C)(sup:R.resources G Q K N F T A budget v r)
 (hidden:I.applications G Q K N F v r)(original:I.applications G Q Q Q F v r)(fit:derives G(Le j(low Q)))
 (orig:derives G(A0.fields Q j(Succ(s 0))(s 1)f arg(s 5)U B0 c cv d dv x h script))
 (du:derives G(nf N(Succ(s 0))U))(bn:derives G(nf N(Succ(Succ(s 0)))B0))
 (left:derives G(op K(s 0)(s 2)(s 3)U dr dh na))(shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;s 3;ur]))
 (right:derives G(op K(Succ(s 0))(Succ(s 2))ur B0 br db nb)):derives G(V.ranks(dst F T A)(s 0)D0 na nb(s 11)c d).
Proof.
 pose(mq:=and_left _ _ _ (B.ready b)). pose(small:=resources _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b(R.credit sup)mq(compact_source _ _ _ (B.small b))mq).
 eapply(solved G Q K N F T A budget v r p q root s D0 C j f arg U B0 c cv d dv x h script ur dr dh na br db nb b sup);[| | |exact fit|exact orig|exact du|exact bn|exact left|exact shift|exact right].
 - intros n k C0 E u a raw sc z;exact(at_evidence G Q K N F T A budget v r j n k C0 E u U a raw sc z sup hidden).
 - intros n k C0 E u a raw sc z;exact(at_evidence G Q K N F T A budget v r j n k C0 E u B0 a raw sc z sup hidden).
 - intros n k C0 E u a raw sc z;exact(at_evidence G Q Q Q F T A budget v r j n k C0 E u(s 5)a raw sc z small original).
Qed.
Definition applications G Q F v r:=forall J f K N,mv G J f->derives J(conditions K)->derives J(bp K(ceil(rn f v)))->derives J(conditions N)->
 I.applications J(rename_parameters f Q)K N(O.rename_parameters f F)(rn f v)(ren f r).
Theorem formed G Q K F T A budget v r p q root s D0 C j f arg U B0 c cv d dv x h script ur dr dh na br db nb
 (b:B.basis G Q F T A budget v r p q root s D0 C)(credit:derives G(Le(iterate 1200 v)budget))
 (mk:derives G(conditions K))(size:derives G(bp K(ceil v)))(go:applications G Q F v r)(fit:derives G(Le j(low Q)))
 (orig:derives G(A0.fields Q j(Succ(s 0))(s 1)f arg(s 5)U B0 c cv d dv x h script))
 (left:derives G(op K(s 0)(s 2)(s 3)U dr dh na))(shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;s 3;ur]))
 (right:derives G(op K(Succ(s 0))(Succ(s 2))ur B0 br db nb)):derives G(V.ranks(dst F T A)(s 0)D0 na nb(s 11)c d).
Proof.
 pose(oper:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ orig))).
 eapply(ArithmeticFusedPathDeclarationProductSource.normals G Q(Succ(s 0))(s 1)f U B0 _ (and_left _ _ _ (B.ready b))oper).
 intros J g N m mn nu nb0.
 unfold V.ranks;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename.
 pose(step:=B.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ credit)as pay;cbn [rename_formula]in pay;rewrite iterate_rename in pay.
 pose proof(m _ mk)as mnK;rewrite conditions_rename in mnK. pose proof(m _ size)as price;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in price.
 pose(sup:=resources _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ step pay mnK price mn).
 pose(mq:=and_left _ _ _ (B.ready step)). pose(qsize:=compact_source _ _ _ (B.small step)).
 eapply(formed_at J(rename_parameters g Q)(rename_parameters g K)N(O.rename_parameters g F)(rn g T)(rn g A)(rn g budget)(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D0)(rn g C)(rn g j)
 (rn g f)(rn g arg)(rn g U)(rn g B0)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g h)(rn g script)(rn g ur)(rn g dr)(rn g dh)(rn g na)(rn g br)(rn g db)(rn g nb)
 step sup(go _ _ _ _ m mnK price mn)(go _ _ _ _ m mq qsize mq)(m _ fit));
 [take m orig A0.fields_ren|exact nu|exact nb0|take m left ArithmeticCapturedBinderRows.row_ren|take m shift fact_rename|take m right ArithmeticCapturedBinderRows.row_ren].
Qed.
End ArithmeticFusedPathDeclarationProductFormation.
Print Assumptions ArithmeticFusedPathDeclarationProductFormation.formed.
