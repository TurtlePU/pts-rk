(** Fixed-table transport of dependent raw lookups under a physical
    context-insertion row. The root guard is produced from the actual
    receiving six-rule WF judgment. A retained binder extends the insertion
    row without changing either the insertion table or the raw receivers. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticLookupShift ArithmeticLookupShiftSetup
 ArithmeticContextInsertionSyntax ArithmeticContextInsertionBounds ArithmeticContextInsertionRules
 ArithmeticInsertionBaseSyntax ArithmeticNormalizedProgram ArithmeticIndexBump ArithmeticSerializationBounds
 ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticFiniteChoiceSyntax ArithmeticCallSyntax
 ArithmeticFiniteComprehension ArithmeticInductionSyntax ArithmeticSuccessorDeductions ArithmeticEquality
 ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandScope Require Classifier.
From ManuscriptOperandWeakening Require Install.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation sh:=shift_term.
Local Abbreviation ext:=TypingProgram.extend. Local Abbreviation wf:=VariablePremises.wf.
Local Abbreviation address:=ArithmeticInsertionBaseSyntax.head.
Local Abbreviation tag:=(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf).
Local Abbreviation ins:=ArithmeticContextInsertionSyntax.insertion.
Local Abbreviation im:=ArithmeticContextInsertionSyntax.model.
Local Abbreviation query:=ArithmeticContextInsertionBounds.query.
Definition predicate h W:=And (Eq(Var 0)(sh h))(shift_formula W).
Lemma instance h W t:inst t(predicate h W)=And(Eq t h)W.
Proof. unfold inst,predicate;cbn[subst_formula subst_term replace_zero];rewrite instantiate_shift_term,ArithmeticFiniteComprehension.remove_shift;reflexivity. Qed.
(** Allocate the one eligible base query. Membership records the six-rule
    judgment which licenses the insertion. No normalized typing model is used. *)
Theorem seed G V H n D C E z Z
 (well:derives G(wf V H(Succ n)(ext D C)E))(bound:derives G(Le(address n D C)z))
 (use:forall J f,TypingViews.moves G J f->forall B,
 derives J(Le B(capacity(Succ(rn f z))))->
 derives J(fact B(Succ(rn f z))tag[Succ(rn f n);ext(rn f D)(rn f C)])->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(w:=wf V H(Succ n)(ext D C)E);pose(t:=address n D C).
 assert(small:bounded(predicate t w)) by (apply bounded_and;[constructor|apply ArithmeticInductionSyntax.rename_bounded,fact_bounded]).
 eapply ex_elim;[exact(ArithmeticFiniteSets.separation G (predicate t w)(Succ z)small)|].
 match goal with |-derives (?F::?T) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);apply(use _ S m (Var 0));[exact(and_left _ _ _(here T F))|];
 pose(tab:=and_right _ _ _(here T F))end.
 apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone;pose proof(m _ bound)as p;
 cbn[rename_formula]in p;rewrite ArithmeticInsertionBaseSyntax.head_rename in p;exact p|].
 assert(inc:derives _ (Le(sh t)(sh z))) by exact(m _ bound).
 pose(B:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ inc).
 pose(P:=use_member _ _ _ _ (sh t)tab B).
 rewrite ArithmeticFormulaActions.instantiate_shift,instance in P.
 pose(mem:=backward _ _ _ P(m _ (and_intro _ _ _ (eq_reflexivity G t) well))).
 unfold t,shift_term in mem;rewrite ArithmeticInsertionBaseSyntax.head_rename in mem;exact mem.
Qed.
Definition params a Y S V I z B:=ArithmeticLookupShiftSetup.LookupShiftParameters
 (a 4)(a 5)(a 6)(a 7)(a 8)(a 9)(a 8)(a 9)Y S V I z B.
Lemma lookup_fee G w:derives G(Le(ArithmeticLookupShiftSetup.target_limit w)(Workspace.price w)).
Proof. pose proof(Workspace.pay G(ArithmeticLookupShiftSetup.target_limit(Var 0))(fun _=>w)w
 ltac:(vm_compute;lia)(fun _=>reflexive _ _))as p.
 unfold ArithmeticLookupShiftSetup.target_limit in p|-*;cbn[subst_term]in p;
 rewrite ArithmeticSerializationBounds.limit_subst,!ArithmeticCallSyntax.invoke_subst in p;exact p. Qed.
Theorem read G a Y S V I z B n D D' k i j t t'
 (F:derives G(funded a))(out:derives G(model Y S(Succ Y)))(room:derives G(Le(Workspace.price(a 8))Y))
 (bank:derives G(im V(a 9)(Succ(a 8))B(Succ z)I(Succ V)))
 (path:derives G(ins I(Succ V)n D k D'))(oldctx:derives G(raw(a 4)(a 5)Context[n;D]))
 (newctx:derives G(raw(a 8)(a 9)Context[Succ n;D']))(old:derives G(raw(a 2)(a 3)Lookup[D;i;t]))
 (shift:derives G(graph(a 6)(a 7)k t t'))(index:derives G(ArithmeticIndexBump.bump k i j)):
 derives G(raw Y S Lookup[D';j;t']).
Proof.
 pose(M:=base _ _ F);pose(P:=params a Y S V I z B).
 apply(ArithmeticLookupShift.lookup_transport G P D n k D' i t t' j);
 [|exact path|exact oldctx|exact newctx|exact(old_mid _ _ _ _ F old)|exact(to_end _ _ _ _ F shift)|exact index].
 apply and_intro;[exact(scope_raw _ _ M)|].
 apply and_intro;[exact(shift_raw _ _ M)|].
 apply and_intro;[exact(target_raw _ _ M)|].
 apply and_intro;[exact(target_raw _ _ M)|].
 apply and_intro;[exact out|]. apply and_intro;[exact bank|].
 apply and_intro;[exact(and_right _ _ _(Classifier.sufficient G a F))|].
 apply and_intro;[exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))))|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[exact(transitive _ _ _ _ (lookup_fee G(a 8))room)|apply eq_reflexivity].
Qed.
(** Every insertion address is paid from visible physical fields. The same
    table and base guard serve every retained binder. *)
Theorem lift G a V I z B b n D D' k A A'
 (bank:derives G(im V(a 9)(Succ(a 8))B(Succ z)I(Succ V)))
 (path:derives G(ins I(Succ V)n D k D'))(ed:derives G(raw(a 8)(a 9)Shift[k;A;A']))
 (fits:Install.fit G b[n;D;D';k;A;A'])(room:derives G(Le(Workspace.price b)V)):
 derives G(ins I(Succ V)(Succ n)(ext D A)(Succ k)(ext D' A')).
Proof.
 pose(v:=fun i=>nth i[n;D;D';k;A;A']Zero).
 pose(t:=query(Succ(Var 0))(ext(Var 1)(Var 4))(Succ(Var 3))(ext(Var 2)(Var 5))).
 pose proof(Workspace.pay G t v b ltac:(vm_compute;lia)(Install.at_field _ _ _ fits))as p.
 unfold t,ext in p;rewrite ArithmeticContextInsertionBounds.query_subst in p;
 cbn[st]in p;rewrite !ArithmeticContextInsertionSyntax.binary_subst in p.
 eapply ArithmeticContextInsertionRules.lift;[exact bank| | | | | | |exact path|exact ed|].
 1-6:eapply transitive;[apply fits;cbn[In];tauto|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact room]].
 apply ArithmeticSuccessorDeductions.successor_monotone;exact(transitive _ _ _ _ p room).
Qed.
Theorem initial G a V I z B b n D C
 (bank:derives G(im V(a 9)(Succ(a 8))B(Succ z)I(Succ V)))
 (base_row:derives G(fact B(Succ z)tag[Succ n;ext D C]))
 (fits:Install.fit G b[n;D;C])(room:derives G(Le(Workspace.price b)V)):
 derives G(ins I(Succ V)n D Zero(ext D C)).
Proof.
 pose(t:=query(Var 0)(Var 1)Zero(ext(Var 1)(Var 2))).
 pose proof(Workspace.pay G t _ b ltac:(vm_compute;lia)(Install.at_field _ _ _ fits))as p.
 unfold t,ext in p;rewrite ArithmeticContextInsertionBounds.query_subst,ArithmeticContextInsertionSyntax.binary_subst in p.
 eapply ArithmeticContextInsertionRules.base;[exact bank| | | |exact base_row|].
 1-3:eapply transitive;[apply fits;cbn[In];tauto|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact room]].
 apply ArithmeticSuccessorDeductions.successor_monotone;exact(transitive _ _ _ _ p room).
Qed.
Print Assumptions seed.
Print Assumptions read.
Print Assumptions initial.
Print Assumptions lift.
