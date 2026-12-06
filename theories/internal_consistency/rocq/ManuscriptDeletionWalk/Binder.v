(** Prepare the actual recursive body call from the preceding deletion
    frame and a compact donor for the active operand certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticEquality ArithmeticSuccessorDeductions.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassTelescope Require SurvivorStep.
From ManuscriptPassTelescope Require Survivors.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassVariableDeletion Require Contexts.
From ManuscriptOperandWeakening Require Result Install.
From ManuscriptOperandWalk Require Endpoint.
From ManuscriptDeletionWalk Require Import Invariant Rules Services Abstraction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation body_state:=Abstraction.state.
Definition witness(t:RoundLogic.env) q i:=match i with 8=>q|_=>t i end.
Definition wires(p a w t:RoundLogic.env):=let b:=bank p in
 And(CertificateLabels.row(p 18)(p 19)(a 8)(t 3))
 (And(LookupBanks.rows b 10 Substitute[Succ(w 2);t 5;a 6;t 1])
 (And(LookupBanks.rows b 10 Substitute[Succ(w 2);t 6;t 3;t 4])
 (LookupBanks.rows b 10 Substitute[Succ(w 2);t 5;a 7;t 2]))).
Lemma wires_ren p a w t f:rename_formula f(wires p a w t)=wires(mapped(rn f)p)(mapped(rn f)a)(mapped(rn f)w)(mapped(rn f)t).
Proof. unfold wires,CertificateLabels.row,LookupBanks.rows;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Local Ltac section_of a:=first[exact a|exact(and_left _ _ _ a)|let r:=constr:(and_right _ _ _ a)in section_of r].
Lemma body_input G p a w t
 (env:derives G(fixed p))(parent:derives G(request p(coords intro_lam a)w))
 (view:derives G(shapes a w t))(r:derives G(ranks p a))(wire:derives G(wires p a w t))
 (ctx:derives G(frame p(body_row a)(body_state a w t)))
 (op:derives G(operand p(body_state a w t))):derives G(request p(body_row a)(body_state a w t)).
Proof.
 pose(sz:=and_left _ _ _ parent);pose(eq:=and_left _ _ _(and_right _ _ _ parent));pose(ck:=and_left _ _ _(and_right _ _ _(and_right _ _ _ parent))).
 pose(s:=left_equality _ _ _ _(and_left _ _ _ view)(and_left _ _ _(and_right _ _ _ sz))).
 pose(l:=left_equality _ _ _ _(and_left _ _ _(and_right _ _ _ view))(and_left _ _ _(and_right _ _ _(and_right _ _ _ sz)))).
 pose(c:=left_equality _ _ _ _(and_right _ _ _(and_right _ _ _ view))(and_right _ _ _(and_right _ _ _(and_right _ _ _ sz)))).
 apply and_intro.
 - unfold sizes. apply and_intro;[exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ r)))(receiver _ p 7 _ eq_refl env))|].
   repeat first[apply and_intro|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|first[exact s|exact l|exact c]]].
 - apply and_intro;[exact(successor _ _ _ eq)|apply and_intro;[exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ ck)|]].
   exact(and_intro _ _ _ ctx(and_intro _ _ _ op wire)).
Qed.
Definition lifted p a w t:=Result.proof_at(p 16)(p 17)(p 14)(p 15)(Succ(w 1))(ext(w 3)(t 0))(ext(w 4)(a 9))
 (w 9)(t 5)(t 6)(t 7)(w 8).
Lemma frame_ren p x w f:rename_formula f(frame p x w)=frame(mapped(rn f)p)(mapped(rn f)x)(mapped(rn f)w).
Proof. unfold frame,Contexts.context,VariablePremises.wf;cbn[rename_formula];rewrite Survivors.mapped_ren,SelectedLookup.invariant_ren,
 GradeSplice.mapped_ren,fact_rename;reflexivity. Qed.
Theorem use_operand G p a w t
 (env:derives G(fixed p))(parent:derives G(inputs p(coords intro_lam a)w))
 (view:derives G(shapes a w t))(r:derives G(ranks p a))(wire:derives G(wires p a w t))
 (ctx:derives G(frame p(body_row a)(body_state a w t)))(raised:derives G(lifted p a w t))
 (ih:derives G(goal p(body_row a)))(fits:forall i,i<16->derives G(Le(w i)(p 25)))
 (visible:forall i,i<14->i<>9->derives G(Le(body_state a w t i)(p 25))):
 derives G(answer p(coords intro_lam a)w).
Proof.
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ raised);intros J f m q sq op.
 rewrite answer_ren;pose(pp:=mapped(rn f)p);pose(aa:=mapped(rn f)a);pose(ww:=mapped(rn f)w);pose(tt:=witness(mapped(rn f)t)q).
 pose proof(m _ env)as E;rewrite fixed_ren in E.
 assert(P:derives J(inputs pp(coords intro_lam aa)ww)).
 { pose proof(m _ parent)as z;unfold inputs in z;cbn[rename_formula]in z;rewrite request_ren,credit_ren in z.
   unfold inputs,request,sizes,credit,frame,cut,mapped in z|-*;repeat rewrite head_ren in z by(cbn;auto 8);exact z. }
 pose proof(m _ view)as V;rewrite shapes_ren in V. pose proof(m _ r)as R;rewrite ranks_ren in R.
 pose proof(m _ wire)as W;rewrite wires_ren in W.
 assert(F:derives J(frame pp(body_row aa)(body_state aa ww tt))).
 { pose proof(m _ ctx)as z;rewrite frame_ren in z;unfold frame,mapped in z;repeat rewrite state_ren in z.
   unfold body_row,child_fields,TypingInduction.regs in z;cbn[nth]in z;unfold ext in z;rewrite !ArithmeticBinaryConstructors.binary_rename in z;exact z. }
 unfold ext in op;rewrite !ArithmeticBinaryConstructors.binary_rename in op.
 pose(data:=body_input J pp aa ww tt E(and_left _ _ _ P)V R W F op).
 assert(I:derives J(goal pp(body_row aa))).
 { pose proof(m _ ih)as z;unfold goal in z;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in z.
   eapply(eq_rect _ (derives J)z _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
   intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;unfold body_row,child_fields,TypingInduction.regs;cbn[nth rename_term];
   unfold ext;rewrite ?ArithmeticBinaryConstructors.binary_rename;reflexivity. }
 assert(fit:forall i,i<14->i<>9->derives J(Le(body_state aa ww tt i)(pp 25))).
 { intros i hi neq;pose proof(m _ (visible i hi neq))as h;cbn[rename_formula]in h;rewrite state_ren in h.
   destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];try lia;exact h. }
 pose(endp:=from_body J pp aa ww tt E P V R(fun i h=>m _ (fits i h))sq I data fit).
 unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);exact endp.
Qed.
Theorem write G p a w t S H L K z erased
 (env:derives G(fixed p))(parent:derives G(inputs p(coords intro_lam a)w))
 (view:derives G(shapes a w t))(r:derives G(ranks p a))(wire:derives G(wires p a w t))
 (ih:derives G(goal p(body_row a)))(fits:forall i,i<16->derives G(Le(w i)(p 25)))
 (site:SurvivorStep.site G(bank p)(w 1)(w 2)(a 1)(w 3)(w 5)(t 5)(a 5)(t 0))
 (decl:derives G(fact(p 15)(Succ(p 14))Code[w 1;t 0;erased]))(eb:derives G(Le erased(p 22)))
 (type_shift:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 7;t 7]))
 (mark_shift:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 6;t 6]))
 (donor:derives G(TypingProgram.model S(p 11)(Succ(p 10))H))(marks:derives G(CertificateLabels.model L K))
 (old_operand:derives G(CertificateLabels.paired L K S H(w 1)(w 3)(w 4)(w 9)(w 5)(w 6)(w 7)(w 8)))
 (sw:derives G(Le S z))(rw:derives G(Le(p 10)z))(size:derives G(Le z(p 25)))
 (raw_room:derives G(Le(Endpoint.width z)(p 12)))(six_room:derives G(Le(Endpoint.width z)(p 14)))
 (label_room:derives G(Le(Endpoint.width z)(p 16)))
 (visible:Install.fit G z[t 0;a 9;ext(w 3)(t 0);ext(w 4)(a 9)]):derives G(answer p(coords intro_lam a)w).
Proof.
 pose(b:=raw_banks _ p env);pose(local:=and_left _ _ _ parent).
 pose(nu:=and_left _ _ _ r);pose(sm:=receiver _ p 7 _ eq_refl env).
 assert(prev:derives G(frame p(coords intro_lam a)w))by(section_of local).
 pose(carry:=fun i(hi:i<16)=>transitive _ _ _ _(fits i hi)(receiver _ p 9 _ eq_refl env)).
 pose(show_decl:=transitive _ _ _ _ (visible (t 0)ltac:(cbn;tauto))(transitive _ _ _ _ size(receiver _ p 9 _ eq_refl env))).
 pose(ca:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 nu)sm).
 pose(j:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 nu)sm).
 assert(fields:Workspace.small G(fun i=>nth i[w 1;w 3;w 4;t 0;a 3;a 9;erased]Zero)(p 22)).
 { intros [|[|[|[|[|[|[|i]]]]]]];first[apply carry;lia|exact show_decl|exact ca|exact j|exact eb|destruct i;apply zero]. }
 pose(six:=receiver _ p 0 _ eq_refl env).
 pose(next:=Contexts.extend G(bank p)(p 14)(p 15)(p 22)(w 1)(w 2)(a 1)(w 3)(a 2)(w 4)(w 5)(t 5)(w 7)(t 7)(w 8)
  (a 5)(t 0)(a 3)(a 9)erased b site prev six type_shift decl nu fields(receiver _ p 4 _ eq_refl env)).
 pose(wf:=and_right _ _ _(and_right _ _ _(and_right _ _ _ next))).
 pose(raised:=Endpoint.younger G S H(p 10)(p 11)z(p 12)(p 13)(p 14)(p 15)L K(p 16)(p 17)
  (w 1)(w 3)(w 4)(t 0)(a 9)(w 9)(w 5)(w 6)(w 7)(w 8)(t 5)(t 6)(t 7)
  sw rw raw_room six_room label_room(model_at b 8 ltac:(simpl;tauto))donor(model_at b 10 ltac:(simpl;tauto))
  six marks(receiver _ p 1 _ eq_refl env)visible wf old_operand (SurvivorStep.operand_shift site)mark_shift type_shift).
 apply(use_operand G p a w t env parent view r wire next raised ih fits).
 pose(cap:=receiver _ p 12 _ eq_refl env).
 pose(se:=transitive _ _ _ _(sz _ _ b)(zw _ _ b)).
 pose(depth:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0(SurvivorStep.context site))(transitive _ _ _ _ se cap)).
 pose(cutoff:=transitive _ _ _ _(ArithmeticSuccessorDeductions.successor_monotone _ _ _(SurvivorStep.cut site))depth).
 pose(d:=transitive _ _ _ _ (visible (ext(w 3)(t 0))ltac:(cbn;tauto))size).
 pose(g:=transitive _ _ _ _ (visible (ext(w 4)(a 9))ltac:(cbn;tauto))size).
 pose(op:=and_left _ _ _(and_right _ _ _ wire));pose(mk:=and_left _ _ _(and_right _ _ _(and_right _ _ _ wire)));
 pose(fm:=and_right _ _ _(and_right _ _ _(and_right _ _ _ wire))).
 pose(fld:=fun i(opcode:opcode) xs(h:derives G(LookupBanks.rows(bank p)10 opcode xs))=>transitive _ _ _ _(Workspace.field _ _ _ _ _ i h)cap).
 pose(family:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 2 type_shift)(transitive _ _ _ _(zw _ _ b)cap)).
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]] hi ne;try lia;
 first[apply zero|exact depth|exact cutoff|exact d|exact g|exact(fld 1 _ _ op)|exact(fld 1 _ _ mk)|exact family|
   exact(fits 8 ltac:(lia))|exact(fld 2 _ _ mk)|exact(fld 3 _ _ op)|exact(fld 3 _ _ mk)|exact(fld 3 _ _ fm)].
Qed.
Print Assumptions write.
