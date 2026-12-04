(** The bounded induction invariant. A digit at position i is the workspace
    width after i layers. The source model and selected pass table are fixed. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticDiscreteOrder
 ArithmeticRawSubstitutionModelSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticClauseFormula
 ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax
 ArithmeticLocalAssignments ArithmeticClauseAssignments ArithmeticSourceModelWitnesses ArithmeticFormulaActions
 ArithmeticHornModelSubstitution ArithmeticDomainDeductions ArithmeticDigitSubstitution ArithmeticQuantifierBlocks ArithmeticPrefixRules.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews Workspace Layers Packets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Record settings := setup {width:term; history:term; service:term; raw:term; seed:term; source:term;
 degree:term; ceiling:term; ledger:term; bits:term; height:term}.
Definition act g p:=setup (g(width p))(g(history p))(g(service p))(g(raw p))(g(seed p))(g(source p))
 (g(degree p))(g(ceiling p))(g(ledger p))(g(bits p))(g(height p)).
Definition input p i a y n s h:=And (Le i (height p)) (And (Le (Succ s) i)
 (And (digit (ledger p)(bits p)i a) (And (old a y)
 (And (sc (seed p)(source p)n s) (sc (seed p)(source p)n h))))).
Definition output p a y n s h:=packet (width p)(history p)a y n Tree [degree p;s;h].
Definition point p i a y n s h:=Imp (input p i a y n s h) (output p a y n s h).
Definition row p i:=ArithmeticBoundedQuantifierBlocks.alls 5 (ceiling p)
 (point (act (up 5) p) (up 5 i) (Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property p:=row (act shift_term p) (Var 0).
Lemma input_ren p i a y n s h f:rename_formula f(input p i a y n s h)=
 input (act(rn f)p)(rn f i)(rn f a)(rn f y)(rn f n)(rn f s)(rn f h).
Proof. unfold input,old,sc;cbn [rename_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,model_rename,!fact_rename;reflexivity. Qed.
Lemma input_sub p i a y n s h f:subst_formula f(input p i a y n s h)=
 input (act(st f)p)(st f i)(st f a)(st f y)(st f n)(st f s)(st f h).
Proof. unfold input,old,sc;cbn [subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,ArithmeticHornModelSubstitution.original_model_subst,!fact_subst;reflexivity. Qed.
Lemma output_ren p a y n s h f:rename_formula f(output p a y n s h)=
 output (act(rn f)p)(rn f a)(rn f y)(rn f n)(rn f s)(rn f h).
Proof. unfold output;rewrite packet_ren;reflexivity. Qed.
Lemma output_sub p a y n s h f:subst_formula f(output p a y n s h)=
 output (act(st f)p)(st f a)(st f y)(st f n)(st f s)(st f h).
Proof. unfold output;rewrite packet_sub;reflexivity. Qed.
Ltac simplify_act := unfold act;cbn [width history service raw seed source degree ceiling ledger bits height].
Lemma row_sub p i f:subst_formula f(row p i)=row(act(st f)p)(st f i).
Proof. unfold row,point;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];
 rewrite input_sub,output_sub; simplify_act;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_ren p i f:rename_formula f(row p i)=row(act(rn f)p)(rn f i).
Proof. unfold row,point;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];
 rewrite input_ren,output_ren; simplify_act;rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_term p i:inst i(property p)=row p i.
Proof. unfold inst,property;rewrite row_sub;destruct p;simplify_act;rewrite !instantiate_shift_term;reflexivity. Qed.
Lemma at_successor p:subst_formula next_subst(property p)=row(act shift_term p)(Succ(Var 0)).
Proof. unfold property;rewrite row_sub;simplify_act;rewrite !ArithmeticOrderDeductions.next_shift;reflexivity. Qed.
Lemma bounded_row p i:bounded(row p i).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[|apply packet_bounded].
 unfold input;apply bounded_and;[apply bounded_le|apply bounded_and;[apply bounded_le|]].
 apply bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|apply bounded_and;[apply ArithmeticRawSubstitutionModelSyntax.original_bounded|]].
 apply bounded_and;apply fact_bounded. Qed.
Lemma read_row G p i a y n s h (P:derives G(row p i))
 (A:derives G(Le a (ceiling p)))(Y:derives G(Le y (ceiling p)))
 (K:derives G(Le (seed p)(ceiling p)))(X:derives G(input p i a y n s h)):
 derives G(output p a y n s h).
Proof.
 pose (pair:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ X)))).
 pose (fs:=and_left _ _ _ pair);pose (hs:=and_right _ _ _ pair).
 pose (v:=fun j=>nth j [h;s;n;y;a] Zero).
 assert (B:forall j,j<5->derives G(Le(v j)(ceiling p))).
 { intros [|[|[|[|[|j]]]]] z;[| | |exact Y|exact A|lia];eapply transitive;[|exact K| |exact K| |exact K];
   first [exact(field _ _ _ _ _ 1 hs)|exact(field _ _ _ _ _ 1 fs)|exact(field _ _ _ _ _ 0 fs)]. }
 pose proof(ArithmeticUniversalBlocks.assigned 5 G _ _ v B P)as Q.
 unfold point in Q;cbn [subst_formula] in Q;rewrite input_sub,output_sub in Q.
 unfold act in Q;cbn [width history service raw seed source degree ceiling ledger bits height] in Q;
 rewrite !ArithmeticLocalAssignments.assign_up in Q;destruct p;exact(imp_elim _ _ _ Q X).
Qed.
Definition introduce G p i
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a y n s h,
 derives J(Le a (rn f(ceiling p)))->derives J(input(act(rn f)p)(rn f i)a y n s h)->derives J(output(act(rn f)p)a y n s h)):
 derives G(row p i).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (go _ _ (ArithmeticSourceModelWitnesses.under_block 5 G (ceiling p) _));[apply under,ArithmeticClauseAssignments.variable_bound;lia|apply here]. Qed.
