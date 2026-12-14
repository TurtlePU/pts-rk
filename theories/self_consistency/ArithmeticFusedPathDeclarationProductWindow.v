(** The output contexts of an arbitrary run of hidden products stay
    bounded by the original context and the single compact observer.
    Extending a binder consumes no additional tower height along the run. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicSortedChildren
 ArithmeticFusedZeroBinderPrice ArithmeticPairEnvelope ArithmeticContextInsertionBounds ArithmeticShiftEnvelopes ArithmeticAdditionCancellation ArithmeticExponentLaws
 ArithmeticTermTowerBounds ArithmeticCapturedBinderRows ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicVariableDepth ArithmeticProjectedBinderWeakening ArithmeticFusedPathDeclarationHiddenBinder ArithmeticFusedPathDeclarationSortRanks
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationAllocation ArithmeticTypedSourcePackets ArithmeticTypedSourceLeafPackets ArithmeticSuccessorDeductions ArithmeticTypedSourceTransfer ArithmeticAuxiliaryTypingConstructors
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticTypingOffsetParameters ArithmeticTypingContext ArithmeticParallelPassObservation ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedPathDeclarationProductWindow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation track:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation ext:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Opaque iterate.
Definition ceiling v:=iterate 1150 v.
Lemma ceiling_ren v f:rn f(ceiling v)=ceiling(rn f v). Proof. apply iterate_rename. Qed.
Local Abbreviation lim:=ArithmeticFusedSymbolicTargetWindow.limit.
Lemma lim_sub v f:subst_term f(lim v)=lim(subst_term f v).
Proof. unfold lim;cbn [subst_term];rewrite ArithmeticContextInsertionBounds.exponent_subst;reflexivity. Qed.
Definition tight G v C D (w:derives G(win(ceiling v)C D))(b:derives G(Le C(ceiling v))):derives G(Le D(iterate 1200 v)).
Proof.
 assert(raw:derives G(Le D(lim(ceiling v))))by(eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact w|apply ArithmeticExponentLaws.monotone,ArithmeticShiftEnvelopes.monotone;[apply reflexive|exact b]]]).
 pose(h:=height(lim(Var 0))). pose(small:=ArithmeticFusedZeroBinderPrice.one lim h lim_sub eq_refl G(ceiling v)(ceiling v)(reflexive _ _)).
 eapply transitive;[exact raw|eapply transitive;[exact small|unfold ceiling;rewrite <-iterate_add;apply height_monotone;unfold h;vm_compute;lia]].
Qed.
Definition extend G Q K F T A budget v r n k C D u U V dr dh a ur c cv
 (ready:derives G(cfg Q F T A budget r))(room:derives G(radius v(dst F T A)))(includeQ:derives G(inc Q(dst F T A)))
 (mk:derives G(conditions K))(size:derives G(bp K(ceiling v)))(credit:derives G(Le(iterate 1200 v)budget))
 (age:derives G(dep(r 0)k n))(w:derives G(win(ceiling v)C D))(fit:derives G(Le(ext C U)(ceiling v)))(prev:derives G(track Q F r n k C D u V))
 (op:derives G(row K n k u U dr dh a))(shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]))
 (dom:derives G(ty(dst F T A)n D a(srt c)))(grade:derives G(num Q c cv)):
 derives G(And(win(ceiling v)(ext C U)(ext D a))(ev Q F r(Succ n)(Succ k)(ext C U)(ext D a)ur)).
Proof.
 pose(ba:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 (and_right _ _ _ op))(and_right _ _ _ size)).
 pose(bn:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 (and_right _ _ _ op))(and_right _ _ _ size)).
 pose(w1:=ArithmeticFusedSymbolicSortedChildren.extend_window G(ceiling v)C D U a w ba). pose(ctx:=tight G v(ext C U)(ext D a)w1 fit).
 assert(pay:derives G(Le(ceiling v)budget))by(eapply transitive with(t:=iterate 1200 v);[apply height_monotone;lia|exact credit]).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age).
 assert(depth1:derives G(Le(Succ k)(iterate 1200 v)))by(eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(transitive _ _ _ _ cut bn)|eapply transitive with(t:=iterate 1(ceiling v));[apply ArithmeticExponentLaws.lower|unfold ceiling;rewrite <-iterate_add;apply height_monotone;lia]]).
 apply and_intro;[exact w1|]. eapply(ArithmeticFusedPathDeclarationHiddenBinder.point G Q K F budget r n k C D u V U a dr dh ur c cv);
 [field ready|exact mk|field ready|field ready|exact(transitive _ _ _ _ (and_left _ _ _ size)pay)|field ready|exact age|
 eapply transitive;[exact depth1|eapply transitive;[exact credit|apply increasing]]|eapply transitive;[exact ctx|eapply transitive;[exact credit|apply increasing]]|
 eapply transitive;[exact bn|eapply transitive;[exact pay|apply increasing]]|eapply transitive;[exact ba|eapply transitive;[exact pay|apply increasing]]|
 exact prev|exact op|exact shift|apply and_intro;[exact dom|eapply(ArithmeticFusedPathDeclarationSortRanks.normal G K(dst F T A)v n k u U dr dh a);[exact mk|exact(and_left _ _ _ (and_right _ _ _ ready))|exact size|exact room|exact op]]|
 exact(ArithmeticTypedSourceTransfer.numeric G Q(dst F T A)Natural[c;cv]includeQ grade)].
Qed.
End ArithmeticFusedPathDeclarationProductWindow.
Print Assumptions ArithmeticFusedPathDeclarationProductWindow.extend.
