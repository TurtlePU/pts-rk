(** Classify the operator of an actual copied application. A new
    lambda is either the physical image of a previous lambda, already
    priced, or the shifted earlier argument selected at this cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticSelectedStampViews ArithmeticOffsetShiftEnvelopes ArithmeticOccurrenceCopyDescent ArithmeticUniformSweepBetaSource ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepEffects
 ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyOperatorView ArithmeticFusedOccurrenceCopyCapturedQuery ArithmeticFusedOccurrenceCopyDeadline ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedSelectedOrigins.
Module ArithmeticFusedOccurrenceCopyOperatorCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation motive:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation view:=ArithmeticFusedOccurrenceCopyOperatorView.cell. Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyActiveLayer.location.
Local Abbreviation hit:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation shape0:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex Q). Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Definition fields (z:fs) cut y l g t a cap fg fh (v:bool) j:=nth j[z 1;cut;y;l;g;t;a;z 2;z 4;cap;fg;fh;z 0;z 6;first_flag(Application v)z]Zero.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H) in get r].
Theorem from_application G Q p cb P s r old d v z f x j i fl xl cap fg fh xg xh k y l g
 (F:frame G p old s d r P)(M:derives G(cm cb))(L:loc G(motive Q)p cb P s r false v z f x j i fl xl cap fg fh xg xh k y l g):
 view G p cb P s r old d(fields z k y l g f fl cap fg fh v).
Proof.
 destruct L as [top kids tree left right on sel cp];pose(obs:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose(parts:=ArithmeticOccurrenceCopyDescent.application G cb k y l f x fl xl j(z 2)(z 3)(z 4)(z 5)(z 10) M ltac:(destruct v;exact cp)).
 constructor;[exact F|exact M|exact on| |eapply and_left;eapply and_right;exact parts|eapply and_left;exact left|destruct v;exact(fst kids)].
 eapply and_left;eapply(ArithmeticSelectedStampViews.application G(guard p)(p 9)(limit(p 1))(p 6)(Succ(z 1))k f x fl xl j g);[get obs|destruct v;exact sel].
Qed.
Definition under_context G p cb P s r old d w A (V:view G p cb P s r old d w):view(A::G)p cb P s r old d w.
Proof. destruct V as [F M on H cp a b];constructor;try solve[apply under;assumption];destruct F;constructor;apply under;assumption. Defined.
Theorem at_lambda G Q p cb P s r old d w i j(V:view G p cb P s r old d w)(head:derives G(shape0 true(w 7)))
 (before:derives G(key(motive Q)true p(Succ(w 0))(w 5)(w 6)i j)):
 derives G(Or(key(motive Q)true p(w 0)(w 7)(w 8)i j)(And(hit cb(w 1)(w 5))(And(shape0 true(w 2))(And(Eq(w 7)(w 2))(Eq(w 8)(w 3)))))).
Proof.
 pose(cp:=ArithmeticFusedOccurrenceCopyOperatorView.copy _ _ _ _ _ _ _ _ _ V);pose(M:=ArithmeticFusedOccurrenceCopyOperatorView.tables _ _ _ _ _ _ _ _ _ V).
 eapply or_elim;[exact(ArithmeticFusedOccurrenceCopyChoice.classify G cb(w 1)(w 2)(w 3)(w 5)(w 6)(w 7)(w 8) M cp head)| |apply or_right,here].
 apply or_left;eapply ArithmeticFusedOccurrenceCopyOperatorView.retained;[apply under_context;exact V|apply here|apply under;exact head|apply under;exact before].
Qed.
Theorem selected_operand G Q p cb P s r old d w i j(V:view G p cb P s r old d w)(picked:derives G(hit cb(w 1)(w 5)))
 (q:derives G(key(motive Q)true p(s 1)(r 6)(r 7)i j)):derives G(key(motive Q)true p(w 0)(w 7)(w 8)i j).
Proof. destruct V as [F M on H cp a b];eapply ArithmeticFusedOccurrenceCopyCapturedQuery.selected;[exact F|exact M|exact on|exact cp|exact picked|exact b|exact q]. Qed.
Theorem at_firing G Q p cb P q s r old d w i j(V:view G p cb P s r old d w)(S:site G(full(motive Q))p q d(Application old)s(r 9))
 (A:derives G(call(full(motive Q))p d old s r))(I:derives G(Le i(rank p)))(J:derives G(Le j(rank p)))(head:derives G(shape0 true(w 7)))
 (before:derives G(key(motive Q)true p(Succ(w 0))(w 5)(w 6)i j))
 (typed:derives G(Imp(hit cb(w 1)(w 5))(key(motive Q)true p(s 1)(s 3)(s 5)i j))):derives G(key(motive Q)true p(w 0)(w 7)(w 8)i j).
Proof.
 eapply or_elim;[exact(at_lambda G Q p cb P s r old d w i j V head before)|apply here|].
 eapply selected_operand;[apply under_context;exact V|eapply and_left;apply here|].
 eapply ArithmeticFusedOccurrenceCopyCapturedQuery.returned.
 - eapply ArithmeticUniformSweepEffects.under_site;exact S.
 - apply under;exact A.
 - eapply ArithmeticFusedOccurrenceCopyDeadline.under_frame;exact(ArithmeticFusedOccurrenceCopyOperatorView.beta _ _ _ _ _ _ _ _ _ V).
 - apply under;exact I.
 - apply under;exact J.
 - eapply imp_elim;[apply under;exact typed|eapply and_left;apply here].
Qed.
End ArithmeticFusedOccurrenceCopyOperatorCases.
Print Assumptions ArithmeticFusedOccurrenceCopyOperatorCases.at_firing.
