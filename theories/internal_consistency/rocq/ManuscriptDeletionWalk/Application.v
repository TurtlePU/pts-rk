(** Install the dependent application at the exact same proof key in six,
    labels and Rewrite. Neither child's final typing instruction is inspected. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticFusedSymbolicVectorClock ArithmeticDomainSyntax ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassCertificateCost Require Rewrite Pricing Nested Double.
From ManuscriptCertificateShells Require Constructors.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptPassDeletedRules Require BinderInstall.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Rules Services ApplicationData ApplicationChildren.
From ManuscriptDeletionWalk Require Abstraction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Local Ltac collect:=repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)end.
Definition destination(a w t:env) cf cu i:=nth i[w 1;w 3;w 4;a 3;a 4;t 6;t 7;t 0;t 1;cf;cu;a 11;a 12;a 13;w 13]Zero.
Theorem post G p a w t cf cu (env:derives G(fixed p))(parent:derives G(inputs p(coords elim_app a)w))
 (site:derives G(details p a w t))(fit:forall i,i<16->derives G(Le(w i)(p 25)))
 (fn:derives G(observed true p a w t cf))(arg:derives G(observed false p a w t cu)):derives G(answer p(coords elim_app a)w).
Proof.
 pose(req:=and_left _ _ _ parent);pose(fund:=and_right _ _ _ parent).
 pose(rank:=and_left _ _ _(and_right _ _ _ site));pose(shape:=and_left _ _ _ site).
 pose(i:=and_left _ _ _ rank);pose(j:=and_left _ _ _(and_right _ _ _ rank));pose(mx:=and_left _ _ _(and_right _ _ _(and_right _ _ _ rank))).
 pose(fee:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ site))))).
 pose(parts:=bounds _ _ _ _ _ req site);destruct parts as [ca cb D B F U H L].
 pose(squared:=ArithmeticPairSquaring.lower G(w 9));pose(dst:=destination a w t cf cu).
 pose(tab:=receiver _ p 3 _ eq_refl env);pose(key:=Pricing.written SubjectTags.application_case dst).
 pose(limit:=and_right _ _ _(and_right _ _ _(and_right _ _ _ fund))).
 pose(trace:=Constructors.typing G(p 21)(p 23)(p 24)(p 20)(w 9)(w 14)(w 15)SubjectTags.application_case a dst(fun _=>w 9)
  tab(receiver _ p 6 _ eq_refl env)limit ltac:(part fund)ltac:(part fund)ltac:(part fund)
  (tt,(ca,(cb,(D,(B,(F,(U,((squared,and_right _ _ _ fn),((squared,and_right _ _ _ arg),tt)))))))))).
 pose(bill:=Nested.accepted _ _ _ _ _ _ _ _ _ tab trace ltac:(part fund)ltac:(part fund)ltac:(part fund)).
 pose(out:=transitive _ _ _ _(transitive _ _ _ _ bill limit)(receiver _ p 8 _ eq_refl env)).
 pose(ceiling:=transitive _ _ _ _(transitive _ _ _ _(and_left _ _ _ fund)(Double.mono _ _ _(Double.operand G(w 14)(w 15))))
    (transitive _ _ _ _ limit(receiver _ p 8 _ eq_refl env))).
 pose(wfit:=fun i(h:i<16)=>transitive _ _ _ _(fit i h)(receiver _ p 9 _ eq_refl env)).
 pose(sf:=and_left _ _ _ shape);pose(sh:=and_right _ _ _ shape);pose(sz:=and_left _ _ _ req).
 pose(full:=transitive _ _ _ _(left_equality _ _ _ _ sf(and_left _ _ _(and_right _ _ _ sz)))ceiling).
 pose(marks:=transitive _ _ _ _(left_equality _ _ _ _ sh(and_left _ _ _(and_right _ _ _(and_right _ _ _ sz))))ceiling).
 pose(term:=transitive _ _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ sz)))ceiling).
 pose(g:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 j)(receiver _ p 7 _ eq_refl env)).
 pose(raw_inc:=transitive _ _ _ _(receiver _ p 7 _ eq_refl env)
   (transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(p 22))(receiver _ p 4 _ eq_refl env))).
 apply(put G p(coords elim_app a)w key);apply and_intro;[|exact trace].
 eapply(BinderInstall.change_wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sf sh(eq_reflexivity _ _)).
 eapply(CertificateJoin.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cf cu _ _ _ _ _ _
 (receiver _ p 0 _ eq_refl env)(receiver _ p 1 _ eq_refl env)raw_inc ltac:(part fee)
 (and_left _ _ _ fn)(and_left _ _ _ arg)i j mx(result_cut _ _ _ _ _ env req site)).
 - eapply transitive;[apply(Install.typing_address _ (p 22))|exact(receiver _ p 4 _ eq_refl env)].
   collect;first[exact out|exact full|exact term|exact g|apply wfit;lia].
 - eapply transitive;[apply(Install.label_address _ (p 22))|exact(receiver _ p 5 _ eq_refl env)].
   collect;first[exact out|exact marks].
Qed.
Definition parent(p a w:env):=inputs p(coords elim_app a)w.
Definition result(p a w:env):=answer p(coords elim_app a)w.
Lemma parent_ren p a w f:rename_formula f(parent p a w)=parent(act f p)(act f a)(act f w).
Proof. unfold parent,inputs;cbn[rename_formula];rewrite request_ren,credit_ren.
 unfold request,sizes,credit,frame,cut,mapped;repeat rewrite Abstraction.head_ren by(cbn;auto 9);reflexivity. Qed.
Lemma result_ren p a w f:rename_formula f(result p a w)=result(act f p)(act f a)(act f w).
Proof. unfold result;rewrite answer_ren;unfold answer,Invariant.rows,mapped;repeat rewrite Abstraction.head_ren by(cbn;auto 9);reflexivity. Qed.
Lemma child_answer_ren fn p a w t f:rename_formula f(answer p(child fn a)(state fn a w t))=
 answer(act f p)(child fn(act f a))(state fn(act f a)(act f w)(act f t)).
Proof. rewrite answer_ren;destruct fn;unfold answer,Invariant.rows,child,state,fields,TypingInduction.regs,mapped;
 cbn[nth];rewrite ?classifier_ren;reflexivity. Qed.
Lemma open_argument G p a w t cf (env:derives G(fixed p))(parent0:derives G(parent p a w))(site:derives G(details p a w t))
 (fit:forall i,i<16->derives G(Le(w i)(p 25)))(fn:derives G(observed true p a w t cf))
 (arg:derives G(answer p(child false a)(state false a w t))):derives G(result p a w).
Proof.
 eapply(open_child G false p a w t _ arg);intros J f m cu ar;rewrite result_ren.
 pose proof(m _ env)as E;rewrite Abstraction.fixed_ren in E.
 pose proof(m _ parent0)as P;rewrite parent_ren in P.
 pose proof(m _ site)as V;rewrite details_ren in V.
 pose proof(m _ fn)as op;rewrite observation_ren in op.
 exact(post J(act f p)(act f a)(act f w)(act f t)(rn f cf)cu E P V(fun i h=>m _ (fit i h))op ar).
Qed.
Theorem from_answers G p a w t (env:derives G(fixed p))(incoming:derives G(parent p a w))
 (site:derives G(details p a w t))(fit:forall i,i<16->derives G(Le(w i)(p 25)))
 (hf:derives G(answer p(child true a)(state true a w t)))
 (hu:derives G(answer p(child false a)(state false a w t))):derives G(result p a w).
Proof.
 eapply(open_child G true p a w t _ hf);intros J f m cf op;rewrite result_ren.
 pose proof(m _ env)as E;rewrite Abstraction.fixed_ren in E.
 pose proof(m _ incoming)as P;rewrite parent_ren in P.
 pose proof(m _ site)as V;rewrite details_ren in V.
 pose proof(m _ hu)as ar;rewrite child_answer_ren in ar.
 exact(open_argument J(act f p)(act f a)(act f w)(act f t)cf E P V(fun i h=>m _ (fit i h))op ar).
Qed.
Theorem from_children G p a w t (env:derives G(fixed p))(incoming:derives G(parent p a w))
 (site:derives G(details p a w t))(fit:forall i,i<16->derives G(Le(w i)(p 25)))
 (fn:derives G(goal p(child true a)))(arg:derives G(goal p(child false a))):derives G(result p a w).
Proof.
 pose(hf:=apply_child G true p a w t env incoming site fit fn);pose(hu:=apply_child G false p a w t env incoming site fit arg).
 exact(from_answers _ _ _ _ _ env incoming site fit hf hu).
Qed.
Print Assumptions from_children.
