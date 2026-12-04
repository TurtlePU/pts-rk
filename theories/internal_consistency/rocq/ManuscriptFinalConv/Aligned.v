(** Consume an actual signed source replay when both selected classifier tags
    are also images of the zero-rank translation. Recover their Church codes
    from the original scopes and keep the signed key at its source price. *)
From Stdlib Require Import List.
From AgreementIntegration Require AgreementRebase.
From ManuscriptFinalConv Require Evidence.
From ManuscriptUntaggedEquality Require Sites Family StagePacket Midpoint.
From ManuscriptSourceCoherence Require Untagged UntaggedView SubstituteState.
From ManuscriptUntaggedErasure Require Erasure Window Total.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Lemma in_state G e a W R V H n s t A B x y z
 (tables:derives G(Sites.tables e))(dst:derives G(raw W R))(aux:derives G(six V H W R))
 (site_raw:le G(e 2)W)(site_six:le G(e 4)V)(eq_raw:le G(a 0)W)(eq_six:le G(a 2)V)
 (budget:le G(a 2)z)(state:derives G(StagePacket.state e a n s t))
 (l:derives G(Sites.site e n s A x))(r:derives G(Sites.site e n t B y)):
 derives G(Evidence.packet V H z n A B).
Proof.
 pose(copy:=fun op xs=>AgreementRebase.store G(e 2)(e 3)(e 4)(e 5)W R V H op xs
   (and_left _ _ _(and_right _ _ _ tables))dst site_raw(and_right _ _ _(and_right _ _ _ tables))aux site_six).
 pose(L:=copy _ _ (and_left _ _ _(and_right _ _ _ l))). pose(R0:=copy _ _ (and_left _ _ _(and_right _ _ _ r))).
 pose(fam:=and_right _ _ _(and_right _ _ _ state)).
 eapply(Sites.take _ _ _ _ _ _ _ _ (Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ fam l r)).
 intros J f ep m cost signed;rewrite Evidence.moved.
 pose proof(m _ (and_left _ _ _ state))as orig;rewrite model_rename in orig.
 pose proof(m _ (and_left _ _ _(and_right _ _ _ state)))as sm;rewrite TypingViews.model_ren in sm.
 pose proof(m _ dst)as dest;rewrite model_rename in dest.
 pose proof(m _ aux)as target;rewrite TypingViews.model_ren in target.
 pose proof(m _ L)as left;pose proof(m _ R0)as right;rewrite fact_rename in left,right.
 eapply Evidence.put;[exact left|exact right| |exact(transitive _ _ _ _ cost(m _ budget))].
 exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ orig dest(m _ eq_raw)sm target(m _ eq_six)signed).
Qed.
Theorem at_sites G e W R V H n s t A B x y z
 (tables:derives G(Sites.tables e))(dst:derives G(raw W R))(aux:derives G(six V H W R))
 (site_raw:le G(e 2)W)(site_six:le G(e 4)V)(eq_raw:le G z W)(eq_six:le G z V)
 (packet:derives G(StagePacket.packet e z n s t))
 (l:derives G(Sites.site e n s A x))(r:derives G(Sites.site e n t B y)):
 derives G(Evidence.packet V H z n A B).
Proof.
 eapply(StagePacket.take _ _ _ _ _ _ _ packet);intros J f m a fits rows;rewrite Evidence.moved.
 pose proof(m _ tables)as tab;rewrite Sites.tables_ren in tab.
 pose proof(m _ dst)as dest;rewrite model_rename in dest.
 pose proof(m _ aux)as target;rewrite TypingViews.model_ren in target.
 pose proof(m _ l)as left;pose proof(m _ r)as right;rewrite Sites.site_ren in left,right.
 exact(in_state J(act f e)a _ _ _ _ _ _ _ _ _ _ _ _ tab dest target(m _ site_raw)(m _ site_six)
   (transitive _ _ _ _ (fits 0 ltac:(repeat constructor))(m _ eq_raw))
   (transitive _ _ _ _ (fits 2 ltac:(repeat constructor))(m _ eq_six))
   (fits 2 ltac:(repeat constructor))rows left right).
Qed.
Lemma choose G Q O e n s A Z (src:derives G(raw Q O))(tables:derives G(Sites.tables e))
 (rw:le G(Window.width Q(e 0))(e 2))(sw:le G(Window.width Q(e 0))(e 4))
 (scope:derives G(fact O(Succ Q)Scope[n;s]))(tag:derives G(Untagged.row(e 0)(e 1)s A))
 (use:forall J f,mv G J f->forall x,derives J(Sites.site(act f e)(rn f n)(rn f s)(rn f A)x)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(has:=Erasure.from_rows _ _ _ _ _ _ _ _ _ _ _ _ src(and_left _ _ _ tables)
 (and_left _ _ _(and_right _ _ _ tables))(and_right _ _ _(and_right _ _ _ tables))rw sw scope tag).
 eapply(Window.open_result _ _ _ _ _ _ has);intros J f m x ready.
 pose proof(m _ tag)as original;rewrite UntaggedView.row_ren in original.
 exact(use J f m x(and_intro _ _ _ original(and_intro _ _ _(and_left _ _ _ ready)(and_left _ _ _(and_right _ _ _ ready))))).
Qed.
Section Chosen.
Variables (G:list formula)(Q O:term)(e:env)(W R V H n s t A B z:term).
Context (src:derives G(raw Q O))(tables:derives G(Sites.tables e))
 (dst:derives G(raw W R))(aux:derives G(six V H W R))
 (rw:le G(Window.width Q(e 0))(e 2))(sw:le G(Window.width Q(e 0))(e 4))
 (site_raw:le G(e 2)W)(site_six:le G(e 4)V)(eq_raw:le G z W)(eq_six:le G z V)
 (packet:derives G(StagePacket.packet e z n s t))
 (rs:derives G(fact O(Succ Q)Scope[n;t]))(rt:derives G(Untagged.row(e 0)(e 1)t B)).
Lemma from_left x (left:derives G(Sites.site e n s A x)):derives G(Evidence.packet V H z n A B).
Proof.
 eapply(choose _ _ _ _ _ _ _ _ src tables rw sw rs rt);intros J f m y right;rewrite Evidence.moved.
 pose proof(m _ tables)as tab;rewrite Sites.tables_ren in tab.
 pose proof(m _ dst)as dest;rewrite model_rename in dest.
 pose proof(m _ aux)as target;rewrite TypingViews.model_ren in target.
 pose proof(m _ packet)as path;rewrite StagePacket.packet_ren in path.
 pose proof(m _ left)as l;rewrite Sites.site_ren in l.
 exact(at_sites _ (act f e) _ _ _ _ _ _ _ _ _ _ _ _ tab dest target(m _ site_raw)(m _ site_six)
   (m _ eq_raw)(m _ eq_six)path l right).
Qed.
End Chosen.
Theorem from_rows G Q O e W R V H n s t A B z
 (src:derives G(raw Q O))(tables:derives G(Sites.tables e))
 (dst:derives G(raw W R))(aux:derives G(six V H W R))
 (rw:le G(Window.width Q(e 0))(e 2))(sw:le G(Window.width Q(e 0))(e 4))
 (site_raw:le G(e 2)W)(site_six:le G(e 4)V)(eq_raw:le G z W)(eq_six:le G z V)
 (packet:derives G(StagePacket.packet e z n s t))
 (ls:derives G(fact O(Succ Q)Scope[n;s]))(rs:derives G(fact O(Succ Q)Scope[n;t]))
 (ltag:derives G(Untagged.row(e 0)(e 1)s A))(rtag:derives G(Untagged.row(e 0)(e 1)t B)):
 derives G(Evidence.packet V H z n A B).
Proof.
 eapply(choose _ _ _ _ _ _ _ _ src tables rw sw ls ltag);intros J f m x left;rewrite Evidence.moved.
 pose proof(m _ tables)as tab;rewrite Sites.tables_ren in tab.
 pose proof(m _ dst)as dest;pose proof(m _ src)as old;rewrite model_rename in dest,old.
 pose proof(m _ aux)as target;rewrite TypingViews.model_ren in target.
 pose proof(m _ packet)as path;rewrite StagePacket.packet_ren in path.
 pose proof(m _ rw)as raw_fee;pose proof(m _ sw)as six_fee;cbn [rename_formula]in raw_fee,six_fee.
 rewrite Total.width_ren in raw_fee,six_fee.
 pose proof(m _ rs)as scoped;rewrite fact_rename in scoped.
 pose proof(m _ rtag)as actual;rewrite UntaggedView.row_ren in actual.
 exact(from_left J (rn f Q)(rn f O)(act f e)(rn f W)(rn f R)(rn f V)(rn f H)(rn f n)(rn f s)(rn f t)(rn f A)(rn f B)(rn f z)old tab dest target raw_fee six_fee(m _ site_raw)(m _ site_six)(m _ eq_raw)(m _ eq_six)path scoped actual x left).
Qed.
Print Assumptions from_rows.
