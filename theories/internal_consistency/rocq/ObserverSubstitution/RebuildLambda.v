(** Use original substitution inversion to weaken an entire argument bank.
    For a lambda returning the selected operand, produce the complete new
    lambda witness, including its selected argument subproof. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticSubstitutionNodeView ArithmeticSubstitutionVariableValues
 ArithmeticQuantifierBlocks ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticFactTransport
 ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticFormulaActions ArithmeticDigitSubstitution.
From PTSrk.FiniteObservations Require Import ObservationProgram VariableCut ArgumentSelection ObservationCases LookupSpine.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftInduction ShiftNodes ShiftBranches CompoundShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation varcode:=(unary TVar).
Local Abbreviation absproof:=(unary CAbstraction).
Local Abbreviation one:=(Succ Zero).

Definition open_row G P k v A b y goal (M:derives G (models P)) (S0:derives G (rawf P Substitute [k;v;lam A b;y]))
 (go:forall J f x z u,extension G J f->derives J (Eq (rn f y) (lam x z))->
   derives J (rawf (map_terms (rn f) P) Shift [Zero;rn f v;u])->
   derives J (rawf (map_terms (rn f) P) Substitute [rn f k;rn f v;rn f A;x])->
   derives J (rawf (map_terms (rn f) P) Substitute [Succ (rn f k);u;rn f b;z])->derives J (rename_formula f goal)):
 derives G goal.
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ _ _ ltac:(component M) S0) as V.
 unfold ArithmeticSubstitutionNodeView.result in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 eapply (go _ _ (Var 2) (Var 1) (Var 0));[apply enter|eapply and_left,here|eapply and_left,and_right,here|
 eapply and_left,and_right,and_right,here|eapply and_right,and_right,and_right,here].
Defined.
Definition bank_data P k a E dom arg A b y xs ds x z u:=And (Eq y (lam x z))
 (And (rawf P Shift [Zero;arg;u]) (And (rawf P Substitute [k;arg;A;x]) (And (rawf P Substitute [Succ k;u;b;z])
 (new P Children [a;cell E dom;u;xs;ds])))).
Definition lifted_bank P k a E dom arg A b y xs ds:=ArithmeticBoundedQuantifierBlocks.exists_block 3 (raw_bound P)
 (bank_data (map_terms (up 3) P) (up 3 k) (up 3 a) (up 3 E) (up 3 dom) (up 3 arg) (up 3 A)
  (up 3 b) (up 3 y) (up 3 xs) (up 3 ds) (Var 2) (Var 1) (Var 0)).
Lemma bank_ren P k a E dom arg A b y xs ds x z u f:rename_formula f (bank_data P k a E dom arg A b y xs ds x z u)=
 bank_data (map_terms (rn f) P) (rn f k) (rn f a) (rn f E) (rn f dom) (rn f arg) (rn f A) (rn f b) (rn f y) (rn f xs) (rn f ds) (rn f x) (rn f z) (rn f u).
Proof. unfold bank_data,rawf,new;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma bank_sub P k a E dom arg A b y xs ds x z u f:subst_formula f (bank_data P k a E dom arg A b y xs ds x z u)=
 bank_data (map_terms (subst_term f) P) (subst_term f k) (subst_term f a) (subst_term f E) (subst_term f dom) (subst_term f arg) (subst_term f A) (subst_term f b) (subst_term f y) (subst_term f xs) (subst_term f ds) (subst_term f x) (subst_term f z) (subst_term f u).
Proof. unfold bank_data,rawf,new;cbn [subst_formula];rewrite !fact_subst;cbn [map subst_term];unfold binary,unary,atom;
 rewrite !ArithmeticCallSyntax.pair_subst,!ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma lifted_ren P k a E dom arg A b y xs ds f:rename_formula f (lifted_bank P k a E dom arg A b y xs ds)=
 lifted_bank (map_terms (rn f) P) (rn f k) (rn f a) (rn f E) (rn f dom) (rn f arg) (rn f A) (rn f b) (rn f y) (rn f xs) (rn f ds).
Proof. unfold lifted_bank;rewrite ArithmeticBoundedClauseSyntax.block_rename,bank_ren,map_up_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Theorem under_binder G P k a E dom arg A b y xs ds (M:derives G (models P))
 (room:derives G (Le (cell E dom) (pool P))) (S0:derives G (rawf P Substitute [k;arg;lam A b;y]))
 (Bank:derives G (old P Children [a;E;arg;xs;ds])):derives G (lifted_bank P k a E dom arg A b y xs ds).
Proof.
 eapply open_row;[exact M|exact S0|];intros J f x z u mv Y U An Body;rewrite lifted_ren.
 unfold lifted_bank;apply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>nth i [u;z;x] Zero)).
 - intros [|[|[|i]]] I;try lia;cbn [nth];first [exact (raw_field _ _ _ _ 2 U)|exact (raw_field _ _ _ _ 3 An)|exact (raw_field _ _ _ _ 3 Body)].
 - rewrite bank_sub,map_assign,!ArithmeticLocalAssignments.assign_up;unfold bank_data.
   apply and_intro;[exact Y|apply and_intro;[exact U|apply and_intro;[exact An|apply and_intro;[exact Body|]]]].
   eapply (CompoundShift.insert_head _ _ false);[shifted mv M|shifted mv room|shifted mv Bank|exact U].
Qed.

Definition use_found G P a E t q goal (D:derives G (found (old_bound P) (old_table P) a E t q))
 (go:forall J f d,extension G J f->derives J (old (map_terms (rn f) P) Tree [rn f a;rn f E;rn f t;rn f q;d])->
 derives J (rename_formula f goal)):derives G goal.
Proof. eapply ex_elim;[exact D|];eapply (go _ S (Var 0));[intros B H;apply under;exact (renaming _ _ S H)|eapply and_right,here]. Defined.
Definition selected_member G P a E xs dom c q db (M:derives G (models P))
 (N:derives G (rawf P Natural [c;one]))
 (O:derives G (old P Tree [a;cell (cell E xs) dom;varcode c;q;db])) : derives G (old P Maximum [xs;q]).
Proof. eapply ObservationCases.newest;[component M|];eapply LookupSpine.pop_old;[component M|].
 eapply VariableCut.read_variable;[component M|component M|exact N|exact O]. Defined.

Definition return_data P a E arg y dom q d:=And (old P Tree [a;E;arg;q;d])
 (new P Tree [a;E;y;pair_term dom q;absproof d]).
Definition returned P a E arg y dom q:=BEx (old_bound P)
 (return_data (map_terms sh P) (sh a) (sh E) (sh arg) (sh y) (sh dom) (sh q) (Var 0)).
Lemma return_ren P a E arg y dom q f:rename_formula f (returned P a E arg y dom q)=returned
 (map_terms (rn f) P) (rn f a) (rn f E) (rn f arg) (rn f y) (rn f dom) (rn f q).
Proof. unfold returned,BEx,return_data,old,new;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];
 rewrite ArithmeticCallSyntax.pair_rename;cbn [map_terms ShiftResources.raw_bound ShiftResources.raw_table ShiftResources.old_bound ShiftResources.old_table ShiftResources.new_bound ShiftResources.new_table];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Definition package G P a E arg y dom q d (D:derives G (old P Tree [a;E;arg;q;d]))
 (T:derives G (new P Tree [a;E;y;pair_term dom q;absproof d])):derives G (returned P a E arg y dom q).
Proof. apply (ex_intro _ _ d);unfold inst,return_data,old,new;cbn [subst_formula];rewrite !fact_subst;cbn [map subst_term replace_zero].
 unfold unary,atom;rewrite !ArithmeticCallSyntax.pair_subst,!ArithmeticCallSyntax.numeral_subst,!instantiate_shift_term.
 cbn [map_terms ShiftResources.old_bound ShiftResources.old_table ShiftResources.new_bound ShiftResources.new_table];rewrite ?instantiate_shift_term;apply and_intro;[exact (old_field _ _ _ _ 4 D)|apply and_intro;assumption]. Defined.

Definition assemble G P a E arg dom q d x z u y (M:derives G (models P))
 (Env:derives G (Le (cell E dom) (pool P))) (ProofRoom:derives G (Le (absproof (old_bound P)) (pool P)))
 (Tok:derives G (Le (pair_term dom q) (pool P))) (Out:derives G (Le y (pool P)))
 (Y:derives G (Eq y (lam x z))) (Z:derives G (Eq z u))
 (Shifted:derives G (rawf P Shift [Zero;arg;u])) (D:derives G (old P Tree [a;E;arg;q;d])):
 derives G (returned P a E arg y dom q).
Proof.
 pose (T:=CompoundShift.insert_head G P true a E dom arg u q d M Env D Shifted).
 apply (package _ _ _ _ _ _ _ _ _ D).
 apply (new_subject G P _ _ _ _ _ _ _ (symmetry _ _ _ Y)),write_lam;[exact M| |exact (new_subject G P _ _ _ _ _ _ _ (symmetry _ _ _ Z) T)].
 apply price;[exact M|cbn;lia|]. repeat split;first [exact tt|apply field;exact Tok|
 apply field;eapply left_equality;[exact Y|exact Out]|
 apply field;eapply transitive;[apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|exact (old_field _ _ _ _ 4 D)]|exact ProofRoom]|
 apply field;eapply transitive;[first [exact (old_field _ _ _ _ 0 D)|exact (old_field _ _ _ _ 1 D)]|component M]].
Defined.

Definition from_argument G P a E arg A c dom q d y (M:derives G (models P))
 (Env:derives G (Le (cell E dom) (pool P))) (ProofRoom:derives G (Le (absproof (old_bound P)) (pool P)))
 (Tok:derives G (Le (pair_term dom q) (pool P))) (N:derives G (rawf P Natural [c;one]))
 (S0:derives G (rawf P Substitute [Zero;arg;lam A (varcode c);y])) (D:derives G (old P Tree [a;E;arg;q;d])):
 derives G (returned P a E arg y dom q).
Proof.
 assert (Out:derives G (Le y (pool P))) by (eapply transitive;[exact (raw_field _ _ _ _ 3 S0)|component M]).
 eapply open_row;[exact M|exact S0|];intros J f x z u mv Y U An Body;rewrite return_ren.
 pose (P':=map_terms (rn f) P).
 assert (m:derives J (models P')) by (shifted mv M).
 assert (n:derives J (rawf P' Natural [rn f c;one])) by (shifted mv N).
 rewrite ArithmeticArgumentPruning.unary_rename in Body.
 eapply (assemble J P' _ _ _ _ _ (rn f d) x z u);[exact m|shifted mv Env|shifted mv ProofRoom|shifted mv Tok|shifted mv Out|exact Y|
 eapply ArithmeticSubstitutionVariableValues.selected_value;[component m|exact n|exact Body]|exact U|shifted mv D].
Defined.

Definition with_member G P a E xs arg A c dom q ds y (M:derives G (models P))
 (Env:derives G (Le (cell E dom) (pool P))) (ProofRoom:derives G (Le (absproof (old_bound P)) (pool P)))
 (Tok:derives G (Le (pair_term dom q) (pool P))) (N:derives G (rawf P Natural [c;one]))
 (S0:derives G (rawf P Substitute [Zero;arg;lam A (varcode c);y])) (Member:derives G (old P Maximum [xs;q]))
 (Bank:derives G (old P Children [a;E;arg;xs;ds])):derives G (returned P a E arg y dom q).
Proof.
 eapply use_found;[eapply ArgumentSelection.select_argument;[component M|exact Member|exact Bank]|].
 intros J f d mv D;rewrite return_ren;eapply (from_argument J (map_terms (rn f) P));
 [shifted mv M|shifted mv Env|shifted mv ProofRoom|shifted mv Tok|shifted mv N|
 let h:=fresh in pose proof (mv _ S0) as h;unfold rawf in h;rewrite fact_rename in h;cbn [map rename_term] in h;
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in h;exact h|exact D].
Defined.

Theorem selected_lambda G P a E xs arg A c dom q db ds y (M:derives G (models P))
 (Env:derives G (Le (cell E dom) (pool P))) (ProofRoom:derives G (Le (absproof (old_bound P)) (pool P)))
 (N:derives G (rawf P Natural [c;one])) (S0:derives G (rawf P Substitute [Zero;arg;lam A (varcode c);y]))
 (Parent:derives G (old P Tree [a;cell E xs;lam A (varcode c);pair_term dom q;db]))
 (Bank:derives G (old P Children [a;E;arg;xs;ds])):derives G (returned P a E arg y dom q).
Proof.
 assert (Tok:derives G (Le (pair_term dom q) (pool P))) by (eapply transitive;[exact (old_field _ _ _ _ 3 Parent)|component M]).
 assert (F:derives G (found (old_bound P) (old_table P) a (cell (cell E xs) dom) (varcode c) q))
   by (eapply VariableCut.lambda_body;[component M|exact Parent]).
 eapply use_found;[exact F|];intros J f d mv D;rewrite return_ren.
 rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in D.
 pose (P':=map_terms (rn f) P).
 assert (m:derives J (models P')) by (shifted mv M).
 assert (n:derives J (rawf P' Natural [rn f c;one])) by (shifted mv N).
 eapply (with_member J P' _ _ (rn f xs));[exact m|shifted mv Env|shifted mv ProofRoom|shifted mv Tok|exact n|
 let h:=fresh in pose proof (mv _ S0) as h;unfold rawf in h;rewrite fact_rename in h;cbn [map rename_term] in h;
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in h;exact h|
 exact (selected_member J P' _ _ _ _ _ _ _ m n D)|shifted mv Bank].
Qed.
Definition parameters:=Tables (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11).
Definition sentence:=Nat.iter 18 All
 (Imp (models parameters)
 (Imp (Le (cell (Var 9) (Var 4)) (pool parameters)) (Imp (Le (absproof (old_bound parameters)) (pool parameters))
 (Imp (rawf parameters Natural [Var 5;one])
 (Imp (rawf parameters Substitute [Zero;Var 7;lam (Var 6) (varcode (Var 5));Var 0])
 (Imp (old parameters Tree [Var 10;cell (Var 9) (Var 8);lam (Var 6) (varcode (Var 5));pair_term (Var 4) (Var 3);Var 2])
 (Imp (old parameters Children [Var 10;Var 9;Var 7;Var 8;Var 1])
 (returned parameters (Var 10) (Var 9) (Var 7) (Var 0) (Var 4) (Var 3))))))))).
Theorem universal:derives [] sentence.
Proof. do 18 apply all_intro;do 7 apply imp_intro;eapply selected_lambda;
 [do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|
  do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions under_binder.
Print Assumptions universal.
