(** Numeric room for the pass. Two consecutive digits budget the old and new
    scoped trees. An intermediate carrier funds the real raw substitution. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticDiscreteOrder
 ArithmeticRawSubstitutionModelSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticClauseFormula
 ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticClauseAssignments ArithmeticSourceModelWitnesses ArithmeticFormulaActions
 ArithmeticDomainDeductions ArithmeticDigitSubstitution ArithmeticQuantifierBlocks ArithmeticPrefixRules
 ArithmeticCallBounds ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticOriginalModelExistence.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews Workspace Layers Packets PassInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation target:=ArithmeticRawSubstitutionModelSyntax.target.
Local Abbreviation scopes:=ArithmeticScopeCarrier.scope_limit.
Definition rates p i a b f:=And (digit (ledger p)(bits p)i b)
 (And (Le(seed p)b) (And (Le(cap(Succ b))(ceiling p))
 (And (Le(Succ b)f) (And (Le(target b)f) (And (Le(scopes f)a)
 (And (Le(price f)a) (And (Le(price a)(width p)) (Le a (service p))))))))).
Definition funds p i a:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (ceiling p)
 (rates (act(up 2)p)(up 2 i)(up 2 a)(Var 1)(Var 0)).
Definition request p i a:=Imp (Le(Succ i)(height p)) (Imp (digit(ledger p)(bits p)(Succ i)a)(funds p i a)).
Definition schedule p:=ArithmeticBoundedQuantifierBlocks.alls 2 (ceiling p)
 (request (act(up 2)p)(Var 1)(Var 0)).
Lemma rates_ren p i a b g f:rename_formula f(rates p i a b g)=
 rates (act(rn f)p)(rn f i)(rn f a)(rn f b)(rn f g).
Proof. unfold rates,price;cbn [rename_formula rename_term];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,
 ArithmeticRawSubstitutionModelSyntax.target_rename,ArithmeticScopeCarrier.scope_limit_rename,!ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma rates_sub p i a b g f:subst_formula f(rates p i a b g)=
 rates (act(st f)p)(st f i)(st f a)(st f b)(st f g).
Proof. unfold rates,price;cbn [subst_formula subst_term];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,
 ArithmeticRawSubstitutionModelSyntax.target_subst,ArithmeticScopeCarrier.scope_limit_subst,!ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma funds_ren p i a f:rename_formula f(funds p i a)=funds(act(rn f)p)(rn f i)(rn f a).
Proof. unfold funds;rewrite ArithmeticBoundedClauseSyntax.block_rename,rates_ren;simplify_act;
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma funds_sub p i a f:subst_formula f(funds p i a)=funds(act(st f)p)(st f i)(st f a).
Proof. unfold funds;rewrite ArithmeticGroundHornSyntax.block_subst,rates_sub;simplify_act;
 rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma schedule_ren p f:rename_formula f(schedule p)=schedule(act(rn f)p).
Proof. unfold schedule,request;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];
 rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,funds_ren;simplify_act;
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma withdraw G p i a (R:derives G(schedule p))(I:derives G(Le i(ceiling p)))(A:derives G(Le a(ceiling p)))
 (L:derives G(Le(Succ i)(height p)))(D:derives G(digit(ledger p)(bits p)(Succ i)a)):derives G(funds p i a).
Proof.
 pose(v:=fun j=>nth j [a;i] Zero).
 assert(B:forall j,j<2->derives G(Le(v j)(ceiling p)))by(intros [|[|j]] h;[exact A|exact I|lia]).
 pose proof(ArithmeticUniversalBlocks.assigned 2 G _ _ v B R)as E.
 unfold request in E;cbn [subst_formula] in E;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,funds_sub in E;
 unfold act in E;cbn [width history service raw seed source degree ceiling ledger bits height] in E;
 rewrite !ArithmeticLocalAssignments.assign_up in E;destruct p;exact(imp_elim _ _ _ (imp_elim _ _ _ E L) D).
Qed.
Definition open_funds G p i a Z (P:derives G(funds p i a))
 (go:forall J f,mv G J f->forall b g,derives J(Le b(rn f(ceiling p)))->
 derives J(rates(act(rn f)p)(rn f i)(rn f a)b g)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact P].
 eapply (go _ _ (ArithmeticSourceModelWitnesses.under_block 2 G (ceiling p) _) (Var 1)(Var 0));
 [apply under,ArithmeticClauseAssignments.variable_bound;lia|apply here]. Qed.
Definition open_original G b Z (go:forall J f,mv G J f->forall y,
 derives J(old(rn f b)y)->derives J(Le y (cap(Succ(rn f b))))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[apply (ArithmeticOriginalModelExistence.exists_model G b (Succ b))|].
 eapply (go _ S (ArithmeticSourceModelWitnesses.under_binder G _) (Var 0));[eapply and_right,here|eapply and_left,here]. Qed.

(** An explicit sufficient successor cost. The ledger need only grow by
    next b. The substitution width itself need never be stored in it. *)
Theorem pay_layer G p i a b (D:derives G(digit(ledger p)(bits p)i b))
 (S0:derives G(Le(seed p)b))(space:derives G(Le(Workspace.next b)a))
 (CA:derives G(Le a(ceiling p)))(CB:derives G(Le(cap(Succ b))(ceiling p)))
 (V:derives G(Le(price a)(width p)))(W:derives G(Le a(service p))):derives G(funds p i a).
Proof.
 pose (v:=fun j=>nth j [middle b;b] Zero).
 assert(F:derives G(Le(middle b)a)).
 { eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|eapply transitive;[apply priced|exact space]]. }
 eapply (ArithmeticWitnessAssignments.witnesses G 2 _ _ v).
 - intros [|[|j]] lim;[exact(transitive _ _ _ _ F CA)| |lia].
   eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _ (successor_room_at _ _))|exact(transitive _ _ _ _ F CA)].
 - rewrite rates_sub;unfold act;cbn [width history service raw seed source degree ceiling ledger bits height];
   rewrite !ArithmeticLocalAssignments.assign_up;destruct p.
   apply and_intro;[exact D|apply and_intro;[exact S0|apply and_intro;[exact CB|]]].
   apply and_intro;[apply successor_room_at|apply and_intro;[apply raw_room|]].
   apply and_intro;[exact(transitive _ _ _ _ (scoped_room _ _) space)|].
   apply and_intro;[exact(transitive _ _ _ _ (priced _ _) space)|apply and_intro;assumption].
Qed.
