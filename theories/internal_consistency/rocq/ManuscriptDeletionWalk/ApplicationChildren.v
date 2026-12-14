(** Independently invoke both actual children of CApplication with the
    active operand, its frame, and the same three receiving tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Rules Services Child ApplicationData.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition oldfn(a:env):=[a 3;a 4;a 5;a 6;a 7;a 8;a 9;a 10].
Lemma prepare G fn p a w t(env:derives G(fixed p))(parent:derives G(request p(coords elim_app a)w))
 (site:derives G(details p a w t)):derives G(request p(child fn a)(state fn a w t)).
Proof.
 pose(root:=and_left _ _ _(and_right _ _ _ site));pose(wires:=and_left _ _ _(and_right _ _ _(and_right _ _ _ site))).
 pose(inv:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ site)))).
 pose(fee:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ site))))).
 pose(parts:=bounds _ _ _ _ _ parent site);destruct parts as [ca cb D B F U H L].
 pose(small:=receiver _ p 7 _ eq_refl env).
 pose(i:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1(and_left _ _ _ root))small).
 pose(g:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 2(and_left _ _ _(and_right _ _ _(and_right _ _ _ root))))small).
 destruct fn;unfold request,sizes;repeat first[solve[part parent]|solve[part wires]|solve[part inv]|solve[part fee]|assumption|apply and_intro].
Qed.
Lemma fit G fn p a w t (env:derives G(fixed p))(site:derives G(details p a w t))
 (parent:forall i,i<16->derives G(Le(w i)(p 25))):
 forall i,i<14->i<>9->derives G(Le(state fn a w t i)(p 25)).
Proof.
 pose(wires:=and_left _ _ _(and_right _ _ _(and_right _ _ _ site))).
 pose(inv:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ site)))).
 pose(s:=and_right _ _ _(and_right _ _ _ wires));pose(ms:=and_right _ _ _(and_right _ _ _ s)).
 pose(reg:=fun i op xs(h:derives G(fact(p 13)(Succ(p 12))op xs))=>transitive _ _ _ _(Workspace.field _ _ _ _ _ i h)(receiver _ p 12 _ eq_refl env)).
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]] hi ne;try lia;try apply zero;try solve[apply parent;lia].
 all:destruct fn;first[exact(reg 2 _ _(and_left _ _ _ ms))|exact(reg 2 _ _(and_right _ _ _ ms))|
 exact(reg 3 _ _(and_left _ _ _ s))|exact(reg 3 _ _(and_left _ _ _(and_right _ _ _ s)))|
 exact(reg 3 _ _(and_left _ _ _ ms))|exact(reg 3 _ _(and_right _ _ _ ms))|
 exact(reg 3 _ _(and_left _ _ _ inv))|exact(reg 3 _ _(and_left _ _ _(and_right _ _ _ inv)))].
Qed.
Theorem apply_child G fn p a w t (env:derives G(fixed p))(parent:derives G(inputs p(coords elim_app a)w))
 (site:derives G(details p a w t))(fits:forall i,i<16->derives G(Le(w i)(p 25)))(ih:derives G(goal p(child fn a))):
 derives G(answer p(child fn a)(state fn a w t)).
Proof.
 eapply(Child.field G p(coords elim_app a)w(child fn a)(state fn a w t)CApplication(oldfn a)(if fn then 6 else 7)
 env(and_right _ _ _ parent)eq_refl ltac:(destruct fn;reflexivity)(ArithmeticPairSquaring.lower _ _)ih
 (prepare _ _ _ _ _ _ env(and_left _ _ _ parent)site)(eq_reflexivity _ _)(fit _ _ _ _ _ _ env site fits)).
Qed.
Definition observed fn p a w t q:=Invariant.rows p(child fn a)(state fn a w t)q.
Lemma natural fn p a w t f q:Invariant.rows(act f p)(act f(child fn a))(act f(state fn a w t))q=
 observed fn(act f p)(act f a)(act f w)(act f t)q.
Proof. destruct fn;unfold observed,Invariant.rows,child,state,fields,TypingInduction.regs,mapped;cbn[nth];rewrite ?classifier_ren;reflexivity. Qed.
Lemma observation_ren fn p a w t q f:rename_formula f(observed fn p a w t q)=observed fn(act f p)(act f a)(act f w)(act f t)(rn f q).
Proof. unfold observed,Invariant.rows,ManuscriptPassCertificateCost.Rewrite.row;cbn[rename_formula];rewrite ManuscriptOperandWeakening.Result.pair_ren,fact_rename;destruct fn;cbn[map rename_term mapped state fields child TypingInduction.regs nth];rewrite ?classifier_ren;reflexivity. Qed.
Lemma open_child G fn p a w t Z (given:derives G(answer p(child fn a)(state fn a w t)))
 (use:forall J f,moves G J f->forall q,derives J(observed fn(act f p)(act f a)(act f w)(act f t)q)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(Child.open_answer _ _ _ _ _ given);intros J f m q r;apply(use J f m q);rewrite <-natural;exact r. Qed.
Print Assumptions apply_child.
