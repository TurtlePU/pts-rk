(** A function which became a lambda during substitution gets its cap bound
    either from the original redex or from the selected argument's grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionNodeData.
Module ArithmeticRankedSubstitutionAssembly.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionNodeData.ArithmeticRankedSubstitutionNodeData.
Local Abbreviation one:=(Succ Zero).
Definition weaken G p X (R:resources G p):resources (X::G) p.
Proof. destruct R;constructor;try (apply under;assumption).
 - intros K f b;apply get_argument0;intros Y y;apply b,under;exact y.
 - intros K f b;apply next_argument0;intros Y y;apply b,under;exact y.
Defined.
Definition weaken_state G p k s X (F:state G p k s):state (X::G) p k s.
Proof.
 destruct F as [R B C O D I];constructor;[apply weaken;exact R|intros i e;apply under;exact (B i e)|apply under;exact C|apply under;exact O| |].
 - destruct k as [[]|[]|[]];try (apply under;exact D);destruct D as [v w];split;apply under;assumption.
 - destruct k as [[]|[]|[]];try exact tt;destruct I as [v w];split;apply under;assumption.
Defined.
Definition weaken_parts G p k s m u a b l h r z X (F:parts G p k s m u a b l h r z):parts (X::G) p k s m u a b l h r z.
Proof. destruct F;constructor;try (apply under;assumption);apply weaken_state;assumption. Defined.
Definition binder_at G p bit s m u a b l h r z (F:parts G p (Binder bit) s m u a b l h r z):concrete G p true bit s m u l r.
Proof. eapply (finish_at G p true bit bit s m u a b l h r z F eq_refl);[destruct bit;exact (tests (parent F))|destruct bit;split;first [exact (and_left _ _ _ (and_right _ _ _ (first F)))|exact (and_left _ _ _ (and_right _ _ _ (second F))) ]]. Defined.
Definition binder G p bit s m u a b l h r z (F:parts G p (Binder bit) s m u a b l h r z):ArithmeticRankedSubstitutionRequest.output G p (Binder bit) s m u.
Proof. apply (close G p m u _ _ (rebuilt true bit s l r) (flag (Binder bit)));exact (binder_at _ _ bit s m u a b l h r z F). Defined.
Definition paid G p old s m u a b l h r z (F:parts G p (Application old) s m u a b l h r z) (E:derives G (Eq h one)):derives G (Le (s 6) (p 9)).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (first F))) as flags;pose proof (imp_elim _ _ _ (and_right _ _ _ flags) E) as cap.
 eapply or_elim;[exact cap| |apply here]. destruct old.
 - apply under;eapply transitive;[eapply and_left;do 2 eapply and_right;exact (tests (parent F))|exact (old_cap F)].
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry,here].
Defined.
Definition app_at G p old (new:bool) s m u a b l h r z (F:parts G p (Application old) s m u a b l h r z)
 (E:derives G (Eq h (if new then one else Zero))):concrete G p false old s m u l r.
Proof.
 pose proof (tests (parent F)) as initial;pose proof (and_left _ _ _ (and_right _ _ _ (first F))) as funmark;pose proof (and_left _ _ _ (and_right _ _ _ (second F))) as argmark.
 eapply (finish_at G p false old new s m u a b l h r z F I).
 - destruct new;apply and_intro;[eapply and_left;exact initial|apply and_intro;[eapply and_left;eapply and_right;exact initial|apply and_intro;[exact (paid _ _ _ _ _ _ _ _ _ _ _ _ F E)|apply eq_reflexivity]]|eapply and_left;exact initial|apply and_intro;[eapply and_left;eapply and_right;exact initial|apply eq_reflexivity]].
 - destruct new;split;try exact argmark.
   all:eapply ArithmeticFactTransport.transport;[|exact funmark];repeat split;first [exact E|apply eq_reflexivity|exact tt].
Defined.
Definition app G p old (new:bool) s m u a b l h r z (F:parts G p (Application old) s m u a b l h r z)
 (E:derives G (Eq h (if new then one else Zero))):ArithmeticRankedSubstitutionRequest.output G p (Application old) s m u.
Proof. apply (close G p m u _ _ (rebuilt false old s l r) (flag (Application old)));exact (app_at _ _ old new s m u a b l h r z F E). Defined.
Theorem application_at G p old s m u a b l h r z (F:parts G p (Application old) s m u a b l h r z):concrete G p false old s m u l r.
Proof.
 eapply or_elim;[eapply and_left;do 2 eapply and_right;exact (first F)|eapply (app_at _ p old false _ _ _ _ _ _ _ _ _ (weaken_parts _ _ _ _ _ _ _ _ _ _ _ _ _ F));apply here|eapply (app_at _ p old true _ _ _ _ _ _ _ _ _ (weaken_parts _ _ _ _ _ _ _ _ _ _ _ _ _ F));apply here].
Qed.
Theorem application G p old s m u a b l h r z (F:parts G p (Application old) s m u a b l h r z):ArithmeticRankedSubstitutionRequest.output G p (Application old) s m u.
Proof. apply (close G p m u _ _ (rebuilt false old s l r) (flag (Application old)));exact (application_at _ _ old s m u a b l h r z F). Defined.
End ArithmeticRankedSubstitutionAssembly.
Print Assumptions ArithmeticRankedSubstitutionAssembly.application.
