(** Admission works for an open proof obligation. A single legal weakening
    cites the very row it would establish. This cyclic table can describe
    a false conclusion and supplies no positive proof of that conclusion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerArithmetization ArithmeticCheckerRules
 ArithmeticCheckerProgram ArithmeticProgramScopes ArithmeticProgramTrace ArithmeticClauseFormula ArithmeticCutCheckerTrace.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ground Matrix Ladder Observer Use Ports Rule Sequent Specialize.
Import Core CommonCodes E ListNotations.
Definition F := Observation.Published.ProofTrace.
Definition names : list sequent := [([],negative F)].
Definition rules : list wire := [([0],0)].
Lemma permitted : writable names rules.
Proof. intros w [<-|[]];constructor;apply wk;intros x h;exact h. Qed.
Lemma scope : Scope.formula_scope 0(negative F).
Proof.
 apply ArithmeticCutCheckerTrace.ArithmeticCutCheckerTrace.relativized_scope.
 change(Scope.formula_scope 2(embed F)/\True);split;[|exact I].
 apply Scope.predicate_embed_scope,ArithmeticProgramScopes.ArithmeticProgramScopes.predicate_trace_scope.
 cbn [ArithmeticCheckerProgram.ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.ArithmeticCheckerProgram.tuple_term
 ArithmeticTreeCodes.ArithmeticTreeCodes.pair_term ArithmeticTreeCodes.ArithmeticTreeCodes.numeral
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.opcode_number ArithmeticClauseFormula.ArithmeticClauseFormula.term_bound];lia.
Qed.
Lemma address : sentence(label names 0)=negative F.
Proof. apply no_added_binder,scope. Qed.
Definition inhabited_refuter em := Use.attack em names rules permitted F address
 Observation.identity_code _ (proj2_sig Observation.identity_trace).
Theorem typed em : Typed ε (proj1_sig(inhabited_refuter em))(Arrow(K names rules)Bottom).
Proof. apply proj2_sig. Qed.
Lemma recorded em p w : let L:=window em names rules permitted F p w in
 eval (tl(tl L))(Observation.environment p w)(scoped F)=Observation.accepts F p w.
Proof.
 pose proof(agreement em names rules permitted F p w)as yes;fold(window em names rules permitted F p w) in yes.
 destruct(window em names rules permitted F p w)as [|r [|s l]];try discriminate;unfold verify in yes.
 apply Bool.andb_true_iff in yes as [_ eq];apply Bool.eqb_prop,eq.
Qed.
Theorem mismatched em :
 eval (tl(tl(window em names rules permitted F Observation.identity_code 0)))
 (Observation.environment Observation.identity_code 0)(scoped F)=false.
Proof. rewrite recorded;exact Observation.mismatched. Qed.
Print Assumptions typed.
Print Assumptions mismatched.
