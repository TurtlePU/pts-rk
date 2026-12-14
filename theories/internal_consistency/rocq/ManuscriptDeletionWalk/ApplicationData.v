(** The physical children of dependent elimination. The same replacement
    certificate is active in both recursive calls. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticPairDeductions.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews ProductPayload.
From ManuscriptPassOutputs Require DeletedApplication.
From ManuscriptDeletionWalk Require Import Invariant Rules Services.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition classifier(a:env) A B:=prod(a 3)(a 4) A B.
Definition fields (fn:bool)(a:env):=if fn then [a 0;a 1;a 2;a 9;a 7;classifier a(a 5)(a 6);a 13]
 else [a 0;a 1;a 2;a 10;a 8;a 5;a 11].
Definition child fn a:=TypingInduction.regs(fields fn a).
(** t = new function and argument, old and new marks of each, substituted
    domain/codomain, lifted operand, and a bound for the raw square. *)
Definition state(fn:bool)(a w t:env)i:=match i with
 |0=>Zero|10=>if fn then t 2 else t 3 |11=>if fn then t 0 else t 1 |12=>if fn then t 4 else t 5
 |13=>if fn then classifier a(t 6)(t 7) else t 6|_=>w i end.
Definition shape(w t:env):=And(Eq(w 11)(ap(t 0)(t 1)))(Eq(w 12)(ap(t 4)(t 5))).
Definition root(p a:env):=And(LookupBanks.rows(bank p)10 Natural[a 3;a 11])
 (And(LookupBanks.rows(bank p)10 Natural[a 4;a 12])(And(LookupBanks.rows(bank p)10 Maximum[Succ(a 11);a 12;a 13])
 (RawWrites.sub(p 12)(p 13)Zero(a 8)(a 6)(a 14)))).
Definition leaves(p a w t:env):=And(CertificateLabels.row(p 18)(p 19)(a 9)(t 2))
 (And(CertificateLabels.row(p 18)(p 19)(a 10)(t 3))
 (And(cut p w(w 5)(a 7)(t 0))(And(cut p w(w 5)(a 8)(t 1))
 (And(cut p w(w 6)(t 2)(t 4))(cut p w(w 6)(t 3)(t 5)))))).
Definition invisible(p a w t:env):=And(cut p w(w 5)(classifier a(a 5)(a 6))(classifier a(t 6)(t 7)))
 (And(cut p w(w 5)(a 5)(t 6))(And(RawWrites.shifted(p 12)(p 13)(w 5)(t 8))
 (RawWrites.sub(p 12)(p 13)(Succ(w 2))(t 8)(a 6)(t 7)))).
Definition scoped(p a w:env):=And(LookupBanks.rows(bank p)10 Scope[Succ(Succ(w 1));a 6])
 (And(LookupBanks.rows(bank p)10 Scope[Succ(w 1);a 8])(LookupBanks.rows(bank p)10 Scope[w 1;w 5])).
Definition room(p a w t:env):=And(Le(classifier a(t 6)(t 7))(p 20))(And(Le(w 1)(t 9))
 (And(Le(t 1)(t 9))(And(Le(t 7)(t 9))(And(Le(it 153(t 9))(p 12))(Le(p 14)(p 16)))))).
Definition details(p a w t:env):=And(shape w t)(And(root p a)(And(leaves p a w t)
 (And(invisible p a w t)(And(scoped p a w)(room p a w t))))).
Lemma classifier_ren a A B f:rn f(classifier a A B)=classifier(act f a)(rn f A)(rn f B).
Proof. apply ProductPayload.prod_ren. Qed.
Lemma details_ren p a w t f:rename_formula f(details p a w t)=details(act f p)(act f a)(act f w)(act f t).
Proof. unfold details,shape,root,leaves,invisible,scoped,room,cut,LookupBanks.rows,CertificateLabels.row,RawWrites.shifted,RawWrites.original;
 cbn[rename_formula];rewrite !fact_rename,!AnswerViews.sub_ren,ArithmeticTermTowerBounds.iterate_rename;
 cbn[map rename_term];unfold ap;rewrite !ArithmeticBinaryConstructors.binary_rename,!classifier_ren;reflexivity. Qed.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition bin_left G tag x y b(h:derives G(Le(binary tag x y)b)):=transitive _ _ _ _
 (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.first_bound G tag x y))h.
Definition bin_right G tag x y b(h:derives G(Le(binary tag x y)b)):=transitive _ _ _ _
 (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.second_bound G tag x y))h.
Definition tag_field G tag x b(h:derives G(Le(unary tag x)b)):=transitive _ _ _ _
 (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(atom tag)x))h.
Record payload G (p a w t:env):Type:=Payload{
 ca:derives G(Le(a 3)(p 20));cb:derives G(Le(a 4)(p 20));domain:derives G(Le(t 6)(p 20));family:derives G(Le(t 7)(p 20));
 fn_size:derives G(Le(t 0)(p 20));arg_size:derives G(Le(t 1)(p 20));fn_mark:derives G(Le(t 4)(p 20));arg_mark:derives G(Le(t 5)(p 20))}.
Definition bounds G p a w t(req:derives G(request p(coords elim_app a)w))(site:derives G(details p a w t)):payload G p a w t.
Proof.
 pose(shape0:=and_left _ _ _ site);pose(sz:=and_left _ _ _ req).
 pose(whole:=left_equality _ _ _ _ (and_left _ _ _ shape0)(and_left _ _ _(and_right _ _ _ sz))).
 pose(mark:=left_equality _ _ _ _ (and_right _ _ _ shape0)(and_left _ _ _(and_right _ _ _(and_right _ _ _ sz)))).
 pose(cost:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ site))))).
 pose(fam:=and_left _ _ _ cost);pose(sp:=bin_left _ _ _ _ _ fam);pose(tags:=bin_left _ _ _ _ _ sp).
 exact(Payload _ _ _ _ _ (tag_field _ _ _ _(bin_left _ _ _ _ _ tags))(tag_field _ _ _ _(bin_right _ _ _ _ _ tags))
 (bin_right _ _ _ _ _ sp)(bin_right _ _ _ _ _ fam)(bin_left _ _ _ _ _ whole)(bin_right _ _ _ _ _ whole)
 (bin_left _ _ _ _ _ mark)(bin_right _ _ _ _ _ mark)).
Defined.
Theorem result_cut G p a w t(env:derives G(fixed p))(req:derives G(request p(coords elim_app a)w))(site:derives G(details p a w t)):
 derives G(RawWrites.sub(p 12)(p 13)Zero(t 1)(t 7)(w 13)).
Proof.
 pose(r:=and_right _ _ _ site);pose(rr:=and_left _ _ _ r);pose(r1:=and_right _ _ _ r);pose(le:=and_left _ _ _ r1);
 pose(r2:=and_right _ _ _ r1);pose(inv:=and_left _ _ _ r2);pose(r3:=and_right _ _ _ r2);pose(sc:=and_left _ _ _ r3);pose(fee:=and_right _ _ _ r3).
 pose(raw:=model_at(raw_banks _ p env)10 ltac:(simpl;tauto)).
 eapply(DeletedApplication.square G(p 12)(p 13)(p 12)(p 13)(w 1)(w 2)(w 5)(a 8)(a 6)(a 14)(t 1)(t 7)(t 8)(w 13)(t 9)).
 - unfold DeletedApplication.diagram;repeat first[solve[part req]|solve[part rr]|solve[part le]|solve[part inv]|solve[part sc]|exact raw|apply and_intro].
 - exact raw.
 - part fee.
 - part fee.
 - part fee.
 - part fee.
Qed.
Print Assumptions result_cut.
