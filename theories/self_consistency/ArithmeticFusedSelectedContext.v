(** The source context, substitution cutoff and physical depth of a
    selected occurrence advance together under a binder. The raw argument
    is the offset of the preceding actual operand by this same cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationTransport ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram
 ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetSetup
 ArithmeticTypedSourceTransfer ArithmeticTypingContext ArithmeticRankStampNodes ArithmeticSelectedProductRoot ArithmeticSelectedProductPrefix ArithmeticRankedLookupInterfaces
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticRankedSubstitutionOffset ArithmeticOffsetShiftTotality ArithmeticOffsetShiftZero ArithmeticSourceModelWitnesses
 ArithmeticOccurrenceBinderAction ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedQuerySource ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedContext.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation O:=ArithmeticTypingOffsetParameters.parameters.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation F:=prefixes. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation cond:=ArithmeticOffsetSubstitutionSetup.conditions.
Local Abbreviation base:=ArithmeticOffsetSubstitutionSetup.source_bound. Local Abbreviation src:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation off P k a b:=(ArithmeticOffsetShiftCoherenceSetup.renamed (ArithmeticOffsetSubstitutionSetup.coherence P) Zero k a b).
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation val:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in field q].
Definition state X P (w:fs) N E k n x:=And(Eq N(Add(w 0)k))(And(Eq n(Add(w 3)k))
 (And(pre(F X)(w 0)(w 1)k E)(off P k(w 5)x))).
Definition position X P w N E k n x t l u b:=And(state X P w N E k n x)
 (And(sel(obs X)(selections X)N k t l(w 7))(move(box w)k x(w 6)t l u b)).
Lemma state_bounded X P w N E k n x:bounded(state X P w N E k n x).
Proof. unfold state;repeat first[apply ArithmeticTypedOffsetPrefix.state_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and|apply bounded_eq]. Qed.
Lemma position_bounded X P w N E k n x t l u b:bounded(position X P w N E k n x t l u b).
Proof. unfold position,move;repeat first[apply state_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and]. Qed.
Lemma state_ren X P w N E k n x f:rename_formula f(state X P w N E k n x)=state(ren f X)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)(rr f w)(rn f N)(rn f E)(rn f k)(rn f n)(rn f x).
Proof. unfold state;cbn [rename_formula rename_term];rewrite ArithmeticTypedOffsetPrefix.state_rename,ArithmeticOffsetShiftCoherenceSetup.renamed_rename;reflexivity. Qed.
Lemma position_ren X P w N E k n x t l u b f:rename_formula f(position X P w N E k n x t l u b)=
 position(ren f X)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)(rr f w)(rn f N)(rn f E)(rn f k)(rn f n)(rn f x)(rn f t)(rn f l)(rn f u)(rn f b).
Proof. unfold position,sel;cbn [rename_formula];rewrite state_ren,ArithmeticSelectedStampProgram.selected_rename,ArithmeticOccurrenceCopyDescent.move_ren;reflexivity. Qed.
Definition offset_zero G P n x (C:derives G(cond P))(sc:derives G(raw(src P)(Succ(base P)) Scope[n;x])):derives G(off P Zero x x).
Proof.
 pose (coh:=ArithmeticOffsetSubstitutionSetup.coherence_conditions G P C).
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G (base P)(src P)(ArithmeticOffsetSubstitutionSetup.offset_bound P)(ArithmeticOffsetSubstitutionSetup.offset_syntax P)(ArithmeticOffsetSubstitutionSetup.offset_table P) Zero n Zero x
 (ArithmeticOffsetSubstitutionSetup.source_model _ _ C)(ArithmeticOffsetShiftCoherenceSetup.original_model _ _ coh)(ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ coh)
 (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ C)(zero _ _)(zero _ _) sc)|].
 match goal with |-derives (?A::?K) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder G A);pose proof(mv _ coh) as M;rewrite ArithmeticOffsetShiftCoherenceSetup.conditions_rename in M;
 pose (hit:=and_right _ _ _ (and_right _ _ _ (here K A))) end.
 unfold shift_formula;rewrite ArithmeticOffsetShiftCoherenceSetup.renamed_rename.
 eapply ArithmeticFactTransport.transport;[|exact hit];repeat first[split|exact tt|apply eq_reflexivity|
 eapply ArithmeticOffsetShiftZero.zero_identity;[exact M|exact hit]].
Defined.
Definition start G X P (w:fs) old T (M:derives G(ready X))(C:derives G(cond P))
 (B:derives G(val(obs X)(w 0)(w 1)old T))(sc:derives G(raw(src P)(Succ(base P)) Scope [w 3;w 5])):
 derives G(state X P w (w 0)(w 1)Zero(w 3)(w 5)).
Proof.
 pose (fm:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))).
 pose (ii:=and_left _ _ _ (and_right _ _ _ fm)).
 apply and_intro;[apply symmetry;apply arithmetic,addition_zero|apply and_intro;[apply symmetry;apply arithmetic,addition_zero|apply and_intro]].
 - eapply ArithmeticTypedOffsetPrefix.initial;[eapply and_left;exact fm|].
   eapply ArithmeticTypingContext.typing_context;[eapply ArithmeticTypingOffsetSetup.source_auxiliary;eapply and_left;exact fm|
    exact(ArithmeticTypedSourceTransfer.auxiliary _ (obs X)(ArithmeticSelectedDeclarationTransport.source(F X)) ArithmeticNormalizedProgram.Typing _ ii B)].
 - exact (offset_zero G P(w 3)(w 5)C sc).
Defined.
Definition advance G X P (w:fs) N E k n x y old T A a i t U
 (M:derives G(ready X))(C:derives G(cond P))(cap:derives G(Le(normal_bound(obs X))(base P)))
 (oldty:derives G(val(obs X)(w 0)(w 1)old T))(sc:derives G(raw(src P)(Succ(base P)) Scope [w 3;w 5]))
 (mdl:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))(S0:derives G(state X P w N E k n x))
 (sh:derives G(ArithmeticOccurrenceBinderAction.raised(box w)x y))
 (NF:derives G(norm(obs X)N A))(ST:derives G(sorted(obs X)N E A a i))(BT:derives G(val(obs X)(Succ N)(xt E A)t U)):
 derives G(state X P w(Succ N)(xt E A)(Succ k)(Succ n)y).
Proof.
 pose (fm:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))).
 pose (ofr:=and_left _ _ _ fm);pose (inc:=and_left _ _ _ (and_right _ _ _ fm)).
 pose (en:=and_left _ _ _ S0);pose (nn:=and_left _ _ _(and_right _ _ _ S0)).
 assert (bd:derives G(Le(Succ k)(normal_bound(obs X)))).
 { eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;eapply right_equality;[apply symmetry;exact en|apply ArithmeticDigitBounds.extend_left]|
   exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 BT)]. }
 pose (baseTy:=ArithmeticTypedSourceTransfer.auxiliary _ (obs X)(ArithmeticSelectedDeclarationTransport.source(F X)) ArithmeticNormalizedProgram.Typing _ inc oldty).
 pose (ty:=ArithmeticTypedSourceTransfer.auxiliary _ (obs X)(ArithmeticSelectedDeclarationTransport.source(F X)) ArithmeticNormalizedProgram.Typing _ inc (and_left _ _ _ ST)).
 pose (nf:=ArithmeticTypedSourceTransfer.auxiliary _ (obs X)(ArithmeticSelectedDeclarationTransport.source(F X)) ArithmeticNormalizedProgram.Normal _ inc NF).
 pose (V:=F X);pose (Z:=ArithmeticSelectedDeclarationTransport.source V);pose (len:=Add(w 0)k).
 assert (tt:derives G(val Z len E A(unary TSort a))) by (eapply ArithmeticFactTransport.transport;[|exact ty];repeat first[split|exact tt|apply eq_reflexivity|exact en]).
 assert (nt:derives G(norm Z len A)) by (eapply ArithmeticFactTransport.transport;[|exact nf];repeat first[split|exact tt|apply eq_reflexivity|exact en]).
 apply and_intro;[eapply transitivity;[apply successor;exact en|apply symmetry;apply arithmetic,addition_successor]|apply and_intro].
 - eapply transitivity;[apply successor;exact nn|apply symmetry;apply arithmetic,addition_successor].
 - apply and_intro.
   + eapply (ArithmeticTypedOffsetPrefix.extension G V(w 0)(w 1)k E A a i (ArithmeticTypingOffsetParameters.scope_bound V)(ArithmeticTypingOffsetParameters.scope_table V));
     [exact ofr|eapply transitive;[exact bd|eapply transitive;[field fm|eapply ArithmeticTypingOffsetModels.amount_input_bound;exact ofr]]|
      eapply ArithmeticTypingOffsetCarrier.typed_context;[exact ofr|exact baseTy]|field S0|
      eapply ArithmeticTypingOffsetModels.scope_original;exact ofr|eapply ArithmeticTypingOffsetModels.scope_context_bound;exact ofr|
      eapply ArithmeticTypingOffsetCarrier.typed_subject;[exact ofr|exact tt]|
      eapply (ArithmeticTypingOffsetInsertion.auxiliary_fact _ V ArithmeticNormalizedProgram.Typing);[exact ofr|exact tt]|
      eapply (ArithmeticTypingOffsetInsertion.auxiliary_fact _ V ArithmeticNormalizedProgram.Normal);[exact ofr|exact nt]|
      eapply (ArithmeticTypingOffsetModels.old_fact _ V Natural);[exact ofr|exact(ArithmeticTypedSourceTransfer.numeric _ (obs X) Z Natural _ inc(and_right _ _ _ ST))]|
      eapply ArithmeticSelectedDeclarationTransport.enough;[exact fm|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 BT)]].
   + eapply (ArithmeticRankedSubstitutionOffset.step G P (box w 0)(box w 1)(w 3)(w 5)k x y);
     [exact C|eapply and_left;exact mdl|eapply transitive;[exact bd|exact cap]|exact sc|field S0|exact sh].
Qed.
End ArithmeticFusedSelectedContext.
Print Assumptions ArithmeticFusedSelectedContext.start.
Print Assumptions ArithmeticFusedSelectedContext.advance.
