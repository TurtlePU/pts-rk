(** Reconstruct a dependent elimination from both shifted physical children. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticCallBounds.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptSignedShift Require RawBuild BetaRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require CertificatePrice Conversion Install Result.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation marks:=SubjectTags.grades.
Local Ltac collect := repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>apply Conversion.nil_fit end.
Theorem write G a V H k n D E ca cb A B f u p q A' B' f' u' p' q' h' v' t t' i j g
 (F:derives G(funded a))(lm:derives G(CertificateLabels.model V H))(lr:derives G(Le(Workspace.price(a 6))V))
 (contexts:Install.fit G(a 6)[Succ n;D;E])(old:derives G(Le(node CApplication[ca;cb;A;B;f;u;p;q])(a 0)))
 (da:derives G(graph(a 6)(a 7)k A A'))(db:derives G(graph(a 6)(a 7)(Succ k)B B'))
 (df:derives G(graph(a 6)(a 7)k f f'))(du:derives G(graph(a 6)(a 7)k u u'))
 (dt:derives G(graph(a 6)(a 7)k t t'))(us:derives G(scope(a 6)(a 7)(Succ n)u'))
 (bs:derives G(scope(a 6)(a 7)(Succ(Succ n))B'))
 (heads:Install.fit G(a 6)[ap f' u';ap h' v';h';v'])
 (ni:derives G(raw(a 2)(a 3)Natural[ca;i]))(nj:derives G(raw(a 2)(a 3)Natural[cb;j]))
 (ng:derives G(raw(a 2)(a 3)Maximum[Succ i;j;g]))(cut:derives G(sub(a 2)(a 3)u B t))
 (pp:derives G(Le p'(bound p)))(pq:derives G(Le q'(bound q)))
 (op:derives G(CertificateLabels.paired V H(a 10)(a 11)(Succ n)D E p' f' h'(prod ca cb A' B')g))
 (arg:derives G(CertificateLabels.paired V H(a 10)(a 11)(Succ n)D E q' u' v' A' i)):
 derives G(Result.proof_at V H(a 10)(a 11)(Succ n)D E(node CApplication[ca;cb;A;B;f;u;p;q])(ap f' u')(ap h' v')t' j).
Proof.
 pose(M:=base _ _ F);pose(r:=shift_raw _ _ M).
 pose(c:=node CApplication[ca;cb;A;B;f;u;p;q]);pose(c':=node CApplication[ca;cb;A';B';f';u';p';q']).
 assert(bill:derives G(Le c'(bound c))).
 { apply CertificatePrice.node_price;repeat match goal with |-CertificatePrice.fields _ (_::_) (_::_)=>apply CertificatePrice.extend
 | |-CertificatePrice.fields _ [] []=>apply CertificatePrice.empty end.
   all:first[exact pp|exact pq|apply ArithmeticPairSquaring.lower|exact(ShiftFrame.size _ _ _ _ _ _ r da)|exact(ShiftFrame.size _ _ _ _ _ _ r db)|exact(ShiftFrame.size _ _ _ _ _ _ r df)|exact(ShiftFrame.size _ _ _ _ _ _ r du)]. }
 pose(paid:=RawBuild.written_room G a c c' M old bill).
 pose(v:=fun x=>nth x[Succ n;D;E;ca;cb;A';B';f';u';p';q';i;j;g;t']Zero).
 pose(l:=fun x=>nth x[ca;cb;A';B';f';u';p';q';h';v']Zero).
 pose(ni':=old_shift _ _ _ _ F ni);pose(nj':=old_shift _ _ _ _ F nj);pose(ng':=old_shift _ _ _ _ F ng).
 pose(ca0:=ShiftFrame.field _ _ _ _ _ 0 ni');pose(cb0:=ShiftFrame.field _ _ _ _ _ 0 nj');
 pose(i0:=ShiftFrame.field _ _ _ _ _ 1 ni');pose(j0:=ShiftFrame.field _ _ _ _ _ 1 nj');pose(g0:=ShiftFrame.field _ _ _ _ _ 2 ng').
 pose(a0:=ShiftFrame.field _ _ _ _ _ 2 da);pose(b0:=ShiftFrame.field _ _ _ _ _ 2 db);
 pose(f0:=ShiftFrame.field _ _ _ _ _ 2 df);pose(u0:=ShiftFrame.field _ _ _ _ _ 2 du);pose(t0:=ShiftFrame.field _ _ _ _ _ 2 dt).
 assert(child:forall x,x<8->derives G(Le(nth x[ca;cb;A';B';f';u';p';q']Zero)(a 6))).
 { intros x hx;eapply transitive;[apply ArithmeticCallBounds.forget_successor;apply child_code;cbn;exact hx|exact paid]. }
 pose(p0:=child 6 ltac:(lia));pose(q0:=child 7 ltac:(lia)).
 apply(Result.put _ _ _ _ _ _ _ _ _ _ _ _ _ c' bill);apply and_intro.
 - apply(Install.typing _ _ _ _ _ (a 6) elim_app v(target_six _ _ M)(six_room _ _ M)).
   + apply Install.at_field;collect;first[assumption|apply contexts;cbn[In];tauto].
   + change(Install.fit G(a 6)[Succ n;D;E;c';ap f' u';t';j]);collect;first[assumption|apply contexts;cbn[In];tauto|apply heads;cbn[In];tauto].
   + cbn;auto 9.
   + apply and_intro;[exact(and_left _ _ _ op)|];apply and_intro;[exact(and_left _ _ _ arg)|apply eq_reflexivity].
   + apply and_intro;[exact(old_end _ _ _ _ F ni)|];apply and_intro;[exact(old_end _ _ _ _ F nj)|];
     apply and_intro;[exact(old_end _ _ _ _ F ng)|];apply and_intro;[exact(BetaRows.shifted_substitution _ _ _ _ _ _ _ _ _ _ M cut us bs du db dt)|apply eq_reflexivity].
 - apply(Install.label _ _ _ (a 6) SubjectTags.application_case l lm lr).
   + apply Install.at_field;collect;first[assumption|apply heads;cbn[In];tauto].
   + change(Install.fit G(a 6)[c';ap h' v']);collect;first[assumption|apply heads;cbn[In];tauto].
   + apply and_intro;[exact(and_right _ _ _ op)|];apply and_intro;[exact(and_right _ _ _ arg)|apply eq_reflexivity].
Qed.
Print Assumptions write.
