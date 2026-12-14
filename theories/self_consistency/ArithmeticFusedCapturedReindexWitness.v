(** An optional ordinary environment map records the unit instance of the
    same lookup map, so hereditary naturality can consume its exact list. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticOffsetShiftBridge ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftCoherenceSetup
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations
 ArithmeticModelCarrier ArithmeticFactTransport ArithmeticFusedCapturedReindexEntries.
Module ArithmeticFusedCapturedReindexWitness.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module O:=ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Module M:=ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Module E:=ArithmeticFusedCapturedReindexEntries.ArithmeticFusedCapturedReindexEntries.
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Record parameters:=Frame { observer:O.parameters; ordinary:option M.parameters }.
Coercion observer:parameters >-> O.parameters.
Definition move f (P:parameters):=Frame (O.map_parameters f P) (option_map (M.map_parameters f) (ordinary P)).
Definition rename_parameters f:=move (rn f).
Definition subst_parameters f:=move (sb f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma move_ext P f g (h:forall t,f t=g t):move f P=move g P.
Proof. destruct P as [p [m|]];unfold move;cbn;eapply f_equal2;try apply O.map_parameters_ext;
 first [apply f_equal,M.map_parameters_ext|reflexivity|exact h];exact h. Qed.
Lemma move_comp P f g:move f (move g P)=move (fun t=>f (g t)) P.
Proof. destruct P as [p [m|]];reflexivity. Qed.
Lemma move_id P:move (fun t=>t) P=P.
Proof. destruct P as [p [m|]];unfold move;cbn [observer ordinary option_map];rewrite O.map_parameters_identity,?M.map_parameters_identity;reflexivity. Qed.
Lemma up_parameters_rename n P f:rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !move_comp;apply move_ext;intro t;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma up_parameters_subst n P f:subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !move_comp;apply move_ext;intro t;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma parameters_inst P t:subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold subst_parameters,rename_parameters;rewrite move_comp;transitivity (move (fun x=>x) P);[apply move_ext;apply instantiate_shift_term|apply move_id]. Qed.
Lemma parameters_assign n P a:subst_parameters (ArithmeticLocalAssignments.assign n a) (up_parameters n P)=P.
Proof. unfold subst_parameters,up_parameters,rename_parameters;rewrite move_comp;transitivity (move (fun x=>x) P);[apply move_ext;apply ArithmeticLocalAssignments.assign_up|apply move_id]. Qed.
Lemma parameters_shift P f:rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !move_comp;apply move_ext;intro t;apply rename_shift. Qed.
Lemma parameters_lift P f:subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold rename_parameters,subst_parameters;rewrite !move_comp;apply move_ext;intro t;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Definition room P m:=And (M.conditions m) (And (Le (O.source_bound P) (M.worker_bound m))
 (And (Le (O.target_bound P) (M.worker_bound m)) (Le (O.completion_bound P) (M.completion_bound m)))).
Definition conditions P:=match ordinary P with
 |Some m=>And (O.conditions P) (room P m)
 |None=>O.conditions P end.
Lemma conditions_rename P f:rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. destruct P as [p [m|]];unfold conditions,room,rename_parameters,move;cbn [observer ordinary option_map rename_formula];
 rewrite O.conditions_rename,?M.conditions_rename;reflexivity. Qed.
Definition original G P (h:derives G (conditions P)):derives G (O.conditions P).
Proof. destruct P as [p [m|]];[exact (and_left _ _ _ h)|exact h]. Defined.

Definition mapped P c d E0 F:=match ordinary P with
 | Some m=>And (E.mapped P c d E0 F) (Imp (Eq d (Succ Zero)) (M.mapped m c E0 F))
 | None=>E.mapped P c d E0 F end.
Lemma mapped_bounded P c d A B:bounded (mapped P c d A B).
Proof. destruct P as [p [m|]];[apply bounded_and;[apply E.mapped_bounded|apply bounded_imp;[constructor|apply fact_bounded]]|apply E.mapped_bounded]. Qed.
Lemma mapped_rename P c d A B f:rename_formula f (mapped P c d A B)=mapped (rename_parameters f P) (rn f c) (rn f d) (rn f A) (rn f B).
Proof. destruct P as [p [m|]];unfold mapped,rename_parameters,move;cbn [observer ordinary option_map rename_formula];
 rewrite E.mapped_rename,?M.mapped_rename;reflexivity. Qed.
Lemma mapped_subst P c d A B f:subst_formula f (mapped P c d A B)=mapped (subst_parameters f P) (sb f c) (sb f d) (sb f A) (sb f B).
Proof. destruct P as [p [m|]];unfold mapped,subst_parameters,move;cbn [observer ordinary option_map subst_formula];
 rewrite E.mapped_subst,?M.mapped_subst;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in field z].
Definition empty G P c d n (h:derives G (conditions P)) (cut:derives G (Le c n)) (hn:derives G (Le n (O.source_bound P)))
 (he:derives G (Le (ArithmeticCheckerProgram.atom GEmpty) (O.source_bound P))):
 derives G (mapped P c d (ArithmeticCheckerProgram.atom GEmpty) (ArithmeticCheckerProgram.atom GEmpty)).
Proof.
 destruct P as [p [m|]];[apply and_intro|exact (E.empty G p c d h)].
 - exact (E.empty G p c d (and_left _ _ _ h)).
 - apply imp_intro,under;apply ArithmeticEnvironmentMapOperations.empty;[field h| |].
   + eapply transitive;[exact cut|eapply transitive;[exact hn|field h]].
   + eapply transitive;[exact he|field h].
Defined.
Definition append G P c d n k A F a b (h:derives G (conditions P)) (cut:derives G (Le c n))
 (hn:derives G (Le n (O.source_bound P))) (he:derives G (Le (ext A a) (O.source_bound P)))
 (dest:derives G (ArithmeticOffsetEnvironmentSyntax.scoped P (Add n d) (Succ k) (ext F b)))
 (sc:derives G (fact (O.base_table P) (Succ (O.base_bound P)) ArithmeticCheckerProgram.Scope [n;a]))
 (parent:derives G (mapped P c d A F)) (off:derives G (E.offset P c d a b)):
 derives G (mapped P c d (ext A a) (ext F b)).
Proof.
 destruct P as [p [m|]];[apply and_intro|exact (E.append G p c d A F a b h parent off)].
 - exact (E.append G p c d A F a b (and_left _ _ _ h) (and_left _ _ _ parent) off).
 - pose proof (and_left _ _ _ h) as hp.
   pose proof (O.coherence G p hp) as coh.
   pose proof (ArithmeticOffsetShiftBridge.zero_fact G (O.offset_parameters p) (O.base_bound p) (O.base_table p) n c a coh (O.base_model _ _ hp) (O.offset_cover _ _ hp) cut sc) as id0.
   apply imp_intro.
   eapply ArithmeticEnvironmentMapOperations.extension.
   + apply under;field h.
   + apply under;eapply transitive;[exact cut|eapply transitive;[exact hn|field h]].
   + apply under;eapply transitive;[exact he|field h].
   + apply under;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [Add n d;Succ k;ext F b] 2 dest)|field h].
   + eapply imp_elim;[apply under;exact (and_right _ _ _ parent)|apply here].
   + eapply (ArithmeticModelCarrier.original_fact _ (O.completion_bound p) (M.completion_bound m) (O.completion_table p) (M.completion_table m)
       ArithmeticCheckerProgram.Shift [c;a;b]);[apply under;field h|apply under;exact (ArithmeticOffsetShiftCoherenceSetup.completion_model _ _ coh)|apply M.completion_model,under;field h|].
     eapply (ArithmeticOffsetShiftCoherence.adjacent _ (O.offset_parameters p) c Zero a a b);[apply under;exact coh|apply under;exact id0|].
     eapply ArithmeticFactTransport.transport;[|apply under;exact off].
     split;[apply eq_reflexivity|split;[apply here|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticFusedCapturedReindexWitness.
Print Assumptions ArithmeticFusedCapturedReindexWitness.append.
