(** Delete a slot in a principal variable immediately under a retained
    binder. The new telescope maps, receiving WF, weakened operand and
    result certificate all come from physical rows. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticPairSquaring ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariableCertificate VariablePremises.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassTelescope Require Survivors SurvivorStep.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptPassVariableDeletion Require Contexts Principal Branches.
From ManuscriptOperandWeakening Require Result Install VariableMarks.
From ManuscriptOperandWalk Require Endpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := TypingProgram.extend.
Local Abbreviation row W R := (fact R (Succ W)).

(** The upper registers have the order used by Branches. Only the six raw
    services occupy slots 0..11. Slot 28 is the physical operand witness. *)
Definition registers (b:env) n C D E F k u v A g idx T grade x y U q TV TH LV LH price : env :=
 fun i => match i with
 |12=>n|13=>C|14=>D|15=>E|16=>F|17=>k|18=>u|19=>v|20=>A|21=>g|22=>idx
 |23=>T|24=>grade|25=>x|26=>y|27=>U|28=>q|29=>TV|30=>TH|31=>LV|32=>LH|33=>price|_=>b i end.

Local Definition prefix_banks G e e' (b:banks G e) (same:forall i,i<12->e' i=e i) : banks G e'.
Proof.
 constructor.
 - intros i member. unfold old;rewrite !same by (cbn in member;lia);exact(model_at b i member).
 - rewrite !same by lia;exact(scope_input b).
 - rewrite !same by lia;exact(generate b).
 - rewrite !same by lia;exact(include_scope b).
 - rewrite !same by lia;exact(scope_output b).
 - rewrite !same by lia;exact(shifting b).
 - rewrite !same by lia;exact(square b).
 - rewrite !same by lia;exact(writing b).
Defined.

Definition context (e:env):=Contexts.context e (e 29)(e 30)(e 33)(e 12)(e 17)(e 13)(e 14)
 (e 15)(e 16)(e 18)(e 20)(e 21).
Definition operand (e:env) c:=Result.proof_at (e 31)(e 32)(e 29)(e 30)(e 12)(e 14)(e 16)c(e 18)(e 19)(e 20)(e 21).
Definition answer (e:env) c:=And (context e) (And (operand e c) (Branches.result e)).

(** Inversion supplies the numerical index, its classifier lookup and its
    grade lookup. The label of the input CVar may be an arbitrary wire. *)
Local Lemma variable G e c V H n LM K h
 (b:banks G e)(ctx:derives G(context e))(weak:derives G(operand e c))
 (six:derives G(TypingProgram.model(e 29)(e 11)(Succ(e 10))(e 30)))
 (labels:derives G(CertificateLabels.model(e 31)(e 32)))
 (pay:derives G(VariableCertificate.room(e 29)(e 10)(e 12)(e 14)(e 16)(e 24)(e 33)))
 (lp:derives G(Le(Workspace.price(e 33))(e 31)))
 (old:derives G(TypingProgram.model V(e 1)(Succ(e 0))H))(inc:derives G(Le V(e 29)))
 (ml:derives G(CertificateLabels.model LM K))
 (source:derives G(CertificateLabels.paired LM K V H n(e 13)(e 15)(VariablePremises.proof_of(e 22))
   (var(e 22))h(e 23)(e 24)))
 (sx:derives G(rows e 10 Substitute[e 17;e 18;var(e 22);e 25]))
 (sy:derives G(rows e 10 Substitute[e 17;e 19;h;e 26]))
 (su:derives G(rows e 10 Substitute[e 17;e 18;e 23;e 27])):derives G(answer e c).
Proof.
 apply and_intro;[exact ctx|apply and_intro;[exact weak|]].
 pose(mk:=VariableMarks.at_leaf _ _ _ _ _ ml(and_right _ _ _ source)).
 assert(label_sub:derives G(rows e 10 Substitute[e 17;e 19;var(e 22);e 26])).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [e 17;e 19;h;e 26]);[|exact sy].
   exact(eq_reflexivity _ _,(eq_reflexivity _ _,(mk,(eq_reflexivity _ _,tt)))). }
 pose(maps:=and_left _ _ _ ctx). pose(r:=and_right _ _ _ ctx).
 pose(sel:=and_left _ _ _ r). pose(r':=and_right _ _ _ r).
 pose(gr:=and_left _ _ _ r'). pose(wf:=and_right _ _ _ r').
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ weak).
 intros J f mv q bound op;rewrite Branches.result_ren.
 pose(a:=fun i=>if Nat.eqb i 28 then q else rn f(e i)).
 assert(site:Branches.site J a).
 { constructor.
   - apply(prefix_banks J (act f e) a (LookupBanks.move G J f e mv b));intros i hi;unfold a,act.
     destruct (PeanoNat.Nat.eqb_spec i 28);[lia|reflexivity].
   - pose proof(mv _ six)as v;rewrite TypingViews.model_ren in v;exact v.
   - pose proof(mv _ labels)as v;unfold CertificateLabels.model in v;
     rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in v;exact v.
   - pose proof(mv _ pay)as v;rewrite VariableCertificate.room_ren in v;exact v.
   - pose proof(mv _ lp)as v;cbn[rename_formula]in v;unfold Workspace.price in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.
   - pose proof(mv _ wf)as v;rewrite VariablePremises.wf_ren in v;exact v.
   - pose proof(mv _ maps)as v;rewrite Survivors.mapped_ren in v;exact v.
   - pose proof(mv _ sel)as v;rewrite SelectedLookup.invariant_ren in v;exact v.
   - pose proof(mv _ gr)as v;rewrite GradeSplice.mapped_ren in v;exact v.
   - exact op.
   - pose proof(mv _ sx)as v;unfold rows in v;rewrite fact_rename in v;cbn[List.map]in v;
     unfold var in v;rewrite ArithmeticArgumentPruning.unary_rename in v;exact v.
   - pose proof(mv _ label_sub)as v;unfold rows in v;rewrite fact_rename in v;cbn[List.map]in v;
     unfold var in v;rewrite ArithmeticArgumentPruning.unary_rename in v;exact v.
   - pose proof(mv _ su)as v;unfold rows in v;rewrite fact_rename in v;exact v. }
 eapply(Principal.from_certificate J a (rn f V)(rn f H)(rn f n)site).
 - pose proof(mv _ old)as v;rewrite TypingViews.model_ren in v;exact v.
 - exact(mv _ inc).
 - pose proof(mv _ (and_left _ _ _ source)) as v;unfold typed in v;rewrite fact_rename in v;cbn[List.map]in v.
   rewrite VariablePremises.proof_ren in v;unfold var in v;rewrite ArithmeticArgumentPruning.unary_rename in v;exact v.
Qed.

Theorem write G b TV TH LV LH price n k C D E F u v A g X X' tag j erased
 V H LM K z c u' v' A' S SH ML MH idx T grade h x y U
 (bank:banks G b)(step:SurvivorStep.site G b n k C D u u' X X')
 (prev:derives G(Contexts.context b TV TH price n k C D E F u A g))
 (six:derives G(TypingProgram.model TV(b 11)(Succ(b 10))TH))(labels:derives G(CertificateLabels.model LV LH))
 (type_shift:derives G(rows b 8 Shift[Zero;A;A']))(label_shift:derives G(rows b 8 Shift[Zero;v;v']))
 (decl:derives G(row TV TH Code[n;X';erased]))(num:derives G(rows b 10 Natural[tag;j]))
 (fields:Workspace.small G (fun i=>nth i[n;D;F;X';tag;j;erased]Zero) price)
 (var_room:derives G(VariableCertificate.room TV(b 10)(Succ n)(ext D X')(ext F j)grade price))
 (lab_room:derives G(Le(Workspace.price price)LV))
 (v0:derives G(Le V z))(w0:derives G(Le(b 8)z))(rw:derives G(Le(Endpoint.width z)(b 10)))
 (tw:derives G(Le(Endpoint.width z)TV))(lw:derives G(Le(Endpoint.width z)LV))
 (op_six:derives G(TypingProgram.model V(b 9)(Succ(b 8))H))(op_labels:derives G(CertificateLabels.model LM K))
 (visible:Install.fit G z[X';j;ext D X';ext F j])
 (op:derives G(CertificateLabels.paired LM K V H n D F c u v A g))
 (old:derives G(TypingProgram.model S(b 1)(Succ(b 0))SH))(inc:derives G(Le S TV))
 (ml:derives G(CertificateLabels.model ML MH))
 (body:derives G(CertificateLabels.paired ML MH S SH (Succ(Succ n))(ext C X)(ext E j)
   (VariablePremises.proof_of idx)(var idx)h T grade))
 (full:derives G(rows b 10 Substitute[Succ k;u';var idx;x]))
 (marks:derives G(rows b 10 Substitute[Succ k;v';h;y]))
 (family:derives G(rows b 10 Substitute[Succ k;u';T;U])):
 derives G(answer(registers b (Succ n)(ext C X)(ext D X')(ext E j)(ext F j)(Succ k)u' v' A' g idx T grade x y U Zero TV TH LV LH price)c).
Proof.
 pose(rr:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ var_room))))).
 pose(ctx:=Contexts.extend G b TV TH price n k C D E F u u' A A' g X X' tag j erased
   bank step prev six type_shift decl num fields rr).
 pose(wf:=and_right _ _ _(and_right _ _ _(and_right _ _ _ ctx))).
 pose(raised:=Endpoint.younger G V H(b 8)(b 9)z(b 10)(b 11)TV TH LM K LV LH n D F X' j c u v A g u' v' A'
   v0 w0 rw tw lw (model_at bank 8 ltac:(simpl;tauto))op_six (model_at bank 10 ltac:(simpl;tauto))six
   op_labels labels visible wf op (SurvivorStep.operand_shift step) label_shift type_shift).
 pose(a:=registers b (Succ n)(ext C X)(ext D X')(ext E j)(ext F j)(Succ k)u' v' A' g idx T grade x y U Zero TV TH LV LH price).
 apply(variable G a c S SH (Succ(Succ n)) ML MH h);try assumption.
 apply(prefix_banks G b a bank);intros i hi;do 12 (destruct i as [|i];[reflexivity|]);lia.
Qed.
Print Assumptions write.
