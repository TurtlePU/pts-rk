(** The numeric subject tagger traverses the physical original proof tree.
    Its two outputs are the complete term and the active lambda labels, in
    the same raw formats as PassMachine.full and PassMachine.labels. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticTreeDeductions
  ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction
  ArithmeticFiniteLeastRelation ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticPositiveClosureSyntax
  ArithmeticPositiveActions ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax ArithmeticHornInstanceSyntax ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticScopeConstructors
  ArithmeticPairDeductions ArithmeticQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticLocalAssignments ArithmeticCallSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.

(** The argument order of Tree is selected label, environment, subject,
    result token and witness. The private Children call checks a witness
    list at the same subject against a domain. *)
Inductive source_rule := sort_case | variable_case | product_case | lambda_case | application_case | conversion_case.
Definition all := [sort_case;variable_case;product_case;lambda_case;application_case;conversion_case].
Definition number k := match k with sort_case=>2 | variable_case=>3 | product_case=>4
 | lambda_case=>5 | application_case=>6 | conversion_case=>7 end.
Definition fields k := match k with sort_case|variable_case=>3 | lambda_case=>7 | _=>6 end.
Definition kids k := match k with sort_case|variable_case=>1 | lambda_case=>3 | _=>2 end.

Definition node k (a : nat -> term) :=
 pair_term (a 0) (pair_term (pair_term (nc (number k)) (codes (map a (seq 1 (fields k)))))
                            (codes (map a (seq (S (fields k)) (kids k))))).
Definition zero_sort := unary TSort (nc 0).
Definition grades a b := binary TApp (unary TSort a) (unary TSort b).
Definition data k (a : nat -> term) := match k with
 | sort_case=>unary TSort (a 3) | variable_case=>unary TVar (a 3)
 | product_case=>binary TPi (binary TApp (grades (a 5) (a 6)) (a 9)) (a 11)
 | lambda_case=>binary TLam (a 11) (a 13)
 | application_case=>binary TApp (a 9) (a 11)
 | conversion_case=>a 9 end.
Definition marks k (a : nat -> term) := match k with
 | sort_case|product_case=>zero_sort | variable_case=>unary TVar (a 3)
 | lambda_case=>binary TLam (grades (a 6) (a 7)) (a 14)
 | application_case=>binary TApp (a 10) (a 12)
 | conversion_case=>a 10 end.
Definition inputs k (a : nat -> term) : list (list term) := match k with
 | sort_case|variable_case=>[]
 | product_case|application_case=>[[a 7;a 9;a 10];[a 8;a 11;a 12]]
 | lambda_case=>[[a 8;a 11;a 12];[a 10;a 13;a 14]]
 | conversion_case=>[[a 7;a 9;a 10]] end.

Definition clause k := Rule (make Tree [node k Var;data k Var;marks k Var]
  (map (invoke Tree) (inputs k Var)) []) (length (inputs k Var)).
Definition program := map clause all.
Definition table V R m H := least (operator program (shift_term V) (shift_term R) (shift_term m)) H (Succ V).
Definition model V H := table V Zero Zero H.
Definition row V H c t m := fact H (Succ V) Tree [c;t;m].

Lemma generic_table G V R m :
 derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ V)) (table (shift_term V) (shift_term R) (shift_term m) (Var 0))).
Proof.
  pose proof (ArithmeticFiniteLeastRelation.construct_least G
    (operator program (shift_term V) (shift_term R) (shift_term m)) (Succ V)
    (operator_bounded _ _ _ _)) as D.
  unfold ArithmeticPositiveActions.insert in D;
  rewrite (operator_rename program V R m S) in D; exact D.
Defined.

Definition build_table G V : derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ V))
 (model (shift_term V) (Var 0))) := generic_table G V Zero Zero.

Definition rank k := match k with sort_case=>0 | variable_case=>1 | product_case=>2
 | lambda_case=>3 | application_case=>4 | conversion_case=>5 end.
Lemma member_rule k : nth_error program (rank k) = Some (clause k).
Proof. destruct k; reflexivity. Qed.

Definition rule_width k := match k with sort_case|variable_case=>5|product_case|application_case=>13
 | lambda_case=>15|conversion_case=>11 end.
Lemma width k : ArithmeticClauseFormula.local_count (body (clause k)) = rule_width k.
Proof. destruct k; reflexivity. Qed.

Lemma row_values G V H xs :
 derives G (ArithmeticClauseInvariant.formulas (map (fun ys=>fact H (Succ V) Tree ys) xs)) ->
 derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate H (Succ V)) (map (invoke Tree) xs)).
Proof.
  induction xs as [|a xs IH]; [exact (fun X=>X)|].
  cbn [map ArithmeticClauseInvariant.formulas ArithmeticClauseInvariant.values];
    rewrite ArithmeticHornInstanceSyntax.predicate_inst; intro X; apply and_intro;
    [exact (and_left _ _ _ X)|apply IH;exact (and_right _ _ _ X)].
Defined.

Definition run G V H k a (M : derives G (model V H))
 (B : forall i, i < rule_width k -> derives G (Le (a i) V))
 (I : derives G (ArithmeticClauseInvariant.formulas
                  (map (fun xs=>fact H (Succ V) Tree xs) (inputs k a))))
 (S : derives G (Le (invoke Tree [node k a;data k a;marks k a]) V)) :
 derives G (row V H (node k a) (data k a) (marks k a)).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G program (clause k) (rank k) V Zero Zero H (Succ V) a);
    [apply member_rule|exact M|rewrite width;exact B| | | | |apply successor_monotone,S].
  - destruct k; apply eq_reflexivity.
  - destruct k; apply eq_reflexivity.
  - pose proof (row_values _ _ _ _ I) as P; destruct k; exact P.
  - destruct k; apply eq_reflexivity.
Defined.

Print Assumptions build_table.
Print Assumptions run.
