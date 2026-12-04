(** Rebuild the lambda with the old introduction grades and the proof of
    its shifted body in the two extended telescopes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticCallBounds.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptSignedShift Require RawBuild.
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
Theorem write G a V H k n D E ca cb A s B p h A' s' B' q h' i j g
 (F:derives G(funded a))(lm:derives G(CertificateLabels.model V H))(lr:derives G(Le(Workspace.price(a 6))V))
 (contexts:Install.fit G(a 6)[Succ n;D;E])(old:derives G(Le(node CAbstraction[ca;cb;A;s;B;p])(a 0)))
 (da:derives G(graph(a 6)(a 7)k A A'))(sb:derives G(graph(a 6)(a 7)(Succ k)s s'))(tb:derives G(graph(a 6)(a 7)(Succ k)B B'))
 (mb:derives G(graph(a 6)(a 7)(Succ k)h h'))
 (heads:Install.fit G(a 6)[lam A' s';lam(marks ca cb)h';prod ca cb A' B'])
 (ni:derives G(fact(a 3)(Succ(a 2))Natural[ca;i]))(nj:derives G(fact(a 3)(Succ(a 2))Natural[cb;j]))
 (ng:derives G(fact(a 3)(Succ(a 2))Maximum[Succ i;j;g]))(price:derives G(Le q(bound p)))
 (body:derives G(CertificateLabels.paired V H(a 10)(a 11)(Succ(Succ n))(ext D A')(ext E i)q s' h' B' j)):
 derives G(Result.proof_at V H(a 10)(a 11)(Succ n)D E(node CAbstraction[ca;cb;A;s;B;p])(lam A' s')(lam(marks ca cb)h')(prod ca cb A' B')g).
Proof.
 pose(M:=base _ _ F);pose(r:=shift_raw _ _ M).
 pose(c:=node CAbstraction[ca;cb;A;s;B;p]);pose(c':=node CAbstraction[ca;cb;A';s';B';q]).
 assert(bill:derives G(Le c'(bound c))).
 { apply CertificatePrice.node_price;repeat match goal with |-CertificatePrice.fields _ (_::_) (_::_)=>apply CertificatePrice.extend
 | |-CertificatePrice.fields _ [] []=>apply CertificatePrice.empty end.
   all:first[exact price|apply ArithmeticPairSquaring.lower|exact(ShiftFrame.size _ _ _ _ _ _ r da)|exact(ShiftFrame.size _ _ _ _ _ _ r sb)|exact(ShiftFrame.size _ _ _ _ _ _ r tb)]. }
 pose(paid:=RawBuild.written_room G a c c' M old bill).
 pose(v:=fun t=>nth t[Succ n;D;E;ca;cb;A';s';B';q;i;j;g]Zero).
 pose(l:=fun t=>nth t[ca;cb;A';s';B';q;h']Zero).
 pose(nri:=old_shift _ _ _ _ F ni);pose(nrj:=old_shift _ _ _ _ F nj);pose(nrg:=old_shift _ _ _ _ F ng).
 pose(ca0:=ShiftFrame.field _ _ _ _ _ 0 nri);pose(cb0:=ShiftFrame.field _ _ _ _ _ 0 nrj);
 pose(i0:=ShiftFrame.field _ _ _ _ _ 1 nri);pose(j0:=ShiftFrame.field _ _ _ _ _ 1 nrj);pose(g0:=ShiftFrame.field _ _ _ _ _ 2 nrg).
 pose(a0:=ShiftFrame.field _ _ _ _ _ 2 da);pose(s0:=ShiftFrame.field _ _ _ _ _ 2 sb);pose(t0:=ShiftFrame.field _ _ _ _ _ 2 tb);pose(h0:=ShiftFrame.field _ _ _ _ _ 2 mb).
 assert(q0:derives G(Le q(a 6)))by(eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _(child_code G CAbstraction[ca;cb;A';s';B';q]5 ltac:(cbn;lia)))|exact paid]).
 apply(Result.put _ _ _ _ _ _ _ _ _ _ _ _ _ c' bill);apply and_intro.
 - apply(Install.typing _ _ _ _ _ (a 6) intro_lam v(target_six _ _ M)(six_room _ _ M)).
   + apply Install.at_field;collect;first[assumption|apply contexts;cbn[In];tauto].
   + change(Install.fit G(a 6)[Succ n;D;E;c';lam A' s';prod ca cb A' B';g]);collect;first[assumption|apply contexts;cbn[In];tauto|apply heads;cbn[In];tauto].
   + cbn;auto 8.
   + apply and_intro;[exact(and_left _ _ _ body)|apply eq_reflexivity].
   + apply and_intro;[exact(old_end _ _ _ _ F ni)|];apply and_intro;[exact(old_end _ _ _ _ F nj)|];
     apply and_intro;[exact(old_end _ _ _ _ F ng)|apply eq_reflexivity].
 - apply(Install.label _ _ _ (a 6) SubjectTags.lambda_case l lm lr).
   + apply Install.at_field;collect;assumption.
   + change(Install.fit G(a 6)[c';lam(marks ca cb)h']);collect;first[assumption|apply heads;cbn[In];tauto].
   + apply and_intro;[exact(and_right _ _ _ body)|apply eq_reflexivity].
Qed.
Print Assumptions write.
