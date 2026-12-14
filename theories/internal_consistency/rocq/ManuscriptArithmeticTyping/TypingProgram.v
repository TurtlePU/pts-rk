(** The six manuscript rules on complete tagged terms. A conversion stores the
    written raw equality between the Church erasures of its two classifiers.
    Original type lookup, shift, substitution and maximum use the original table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticHornProofs ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation
 ArithmeticFiniteSetActions ArithmeticPositiveActions.
From ManuscriptArithmeticEquations Require EquationProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.
Local Abbreviation env := (nat -> term).
Local Abbreviation query := (opcode * list term)%type.
Definition sort := unary TSort.
Definition var := unary TVar.
Definition ap := binary TApp.
Definition lam := binary TLam.
Definition extend := binary GExtend.
Definition prod a b A B := binary TPi (ap (ap (sort a) (sort b)) A) B.
Definition dummy := sort (nc 2).
Definition tuple x y z A B := lam dummy (ap (ap (ap (ap (ap (var (nc 0)) x) y) z) A) B).
Definition universe high := tuple (sort (nc 1)) (sort high) (sort (nc 3)) dummy dummy.
Definition pi_code a b A B := tuple (sort (nc 0)) (sort a) (sort b) A B.
Definition plus3 a := Succ (Succ (Succ a)).
Definition er n t u : query := (Code,[n;t;u]).
Definition wf n D E : query := (Children,[n;D;E]).
Definition typing n D E p t T g : query := (ArithmeticCheckerProgram.Rule,[n;D;E;p;t;T;g]).
Definition grade_at E i g : query := (Maximum,[E;i;g]).
Definition neutral t : query := (Positive,[t]).
Definition raw_eq n p u v : query := (Tree,[n;p;u;v]).
Definition number c a : query := (Natural,[c;a]).
Definition shifted u v : query := (Shift,[Zero;u;v]).
Definition rank a b r : query := (Maximum,[Succ a;b;r]).
Definition node tag args := unary tag (codes args).

Inductive instruction := erase_sort | erase_var | erase_pi | erase_lam | erase_app
 | neutral_sort | neutral_var | neutral_pi | neutral_app
 | grade_zero | grade_next | ctx_nil | ctx_cons | ax_sort | ax_var | ax_pi | intro_lam | elim_app | conversion.
Definition instructions := [erase_sort;erase_var;erase_pi;erase_lam;erase_app;neutral_sort;neutral_var;neutral_pi;neutral_app;grade_zero;grade_next;ctx_nil;ctx_cons;
                            ax_sort;ax_var;ax_pi;intro_lam;elim_app;conversion].
Definition head_row k (v:env) : query :=
 let n:=v 0 in let D:=v 1 in let E:=v 2 in match k with
 | erase_sort=>er n (sort (v 1)) (universe (v 3))
 | erase_var=>er n (var (v 1)) (var (v 1))
 | erase_pi=>er n (prod (v 1) (v 2) (v 3) (v 4)) (pi_code (v 7) (v 8) (v 11) (v 12))
 | erase_lam=>er n (lam (v 1) (v 2)) (lam dummy (v 4))
 | erase_app=>er n (ap (v 1) (v 2)) (ap (v 3) (v 4))
 | neutral_sort=>neutral (sort (v 0)) | neutral_var=>neutral (var (v 0))
 | neutral_pi=>neutral (binary TPi (v 0) (v 1)) | neutral_app=>neutral (ap (v 0) (v 1))
 | grade_zero=>grade_at (extend (v 0) (v 1)) Zero (v 1)
 | grade_next=>grade_at (extend (v 0) (v 1)) (Succ (v 2)) (v 3)
 | ctx_nil=>wf Zero (atom GEmpty) (atom GEmpty)
 | ctx_cons=>wf (Succ n) (extend D (v 3)) (extend E (v 5))
 | ax_sort=>typing n D E (node CSort [v 3]) (sort (v 3)) (sort (nc 0)) Zero
 | ax_var=>typing n D E (node CVar [v 3]) (var (v 3)) (v 5) (v 6)
 | ax_pi=>typing n D E (node CProduct [v 3;v 4;v 5;v 6]) (prod (v 3) (v 4) (v 5) (v 6)) (sort (v 10)) Zero
 | intro_lam=>typing n D E (node CAbstraction [v 3;v 4;v 5;v 6;v 7;v 8])
      (lam (v 5) (v 6)) (prod (v 3) (v 4) (v 5) (v 7)) (v 11)
 | elim_app=>typing n D E (node CApplication [v 3;v 4;v 5;v 6;v 7;v 8;v 9;v 10])
      (ap (v 7) (v 8)) (v 14) (v 12)
 | conversion=>typing n D E (node CConversion [v 3;v 4;v 5;v 6]) (v 7) (v 4) (v 8)
 end.
Definition recursive_rows k (v:env) : list query :=
 let n:=v 0 in let D:=v 1 in let E:=v 2 in match k with
 | erase_pi=>[er n (v 3) (v 9);er (Succ n) (v 4) (v 10)]
 | erase_lam=>[er n (v 1) (v 3);er (Succ n) (v 2) (v 4)]
 | erase_app=>[er n (v 1) (v 3);er n (v 2) (v 4)]
 | neutral_app=>[neutral (v 0)]
 | grade_next=>[grade_at (v 0) (v 2) (v 3)]
 | ctx_cons=>[wf n D E;er n (v 3) (v 6)]
 | ax_sort=>[wf n D E]
 | ax_var=>[wf n D E;grade_at E (v 4) (v 6)]
 | ax_pi=>[wf n D E;er n (v 5) (v 11);er (Succ n) (v 6) (v 12)]
 | intro_lam=>[typing (Succ n) (extend D (v 5)) (extend E (v 9)) (v 8) (v 6) (v 7) (v 10)]
 | elim_app=>[typing n D E (v 9) (v 7) (prod (v 3) (v 4) (v 5) (v 6)) (v 13);
              typing n D E (v 10) (v 8) (v 5) (v 11)]
 | conversion=>[typing n D E (v 5) (v 7) (v 3) (v 8);er n (v 3) (v 9);er n (v 4) (v 10);
                raw_eq n (v 6) (v 9) (v 10)]
 | _=>[] end.
Definition original k (v:env) : list query := match k with
 | erase_sort=>[number (v 1) (v 2);number (v 3) (plus3 (v 2))]
 | erase_var=>[number (v 1) (v 2)]
 | erase_pi=>[number (v 1) (v 5);number (v 2) (v 6);
      number (v 7) (plus3 (v 5));number (v 8) (plus3 (v 6));
      shifted (v 9) (v 11);shifted (lam dummy (v 10)) (v 12)]
 | ctx_cons=>[number (v 4) (v 5)]
 | ax_sort=>[number (v 3) (v 4)]
 | ax_var=>[number (v 3) (v 4);(Lookup,[v 1;v 4;v 5])]
 | ax_pi=>[number (v 3) (v 7);number (v 4) (v 8);rank (v 7) (v 8) (v 9);number (v 10) (v 9)]
 | intro_lam=>[number (v 3) (v 9);number (v 4) (v 10);rank (v 9) (v 10) (v 11)]
 | elim_app=>[number (v 3) (v 11);number (v 4) (v 12);rank (v 11) (v 12) (v 13);
              (Substitute,[Zero;v 8;v 6;v 14])]
 | _=>[] end.
Definition clause k := let q:=head_row k Var in
 ArithmeticRelativeHornSyntax.Rule (make (fst q) (snd q)
   (map EquationProgram.request (recursive_rows k Var) ++ map EquationProgram.request (original k Var))
   (match k with erase_var=>[ArithmeticHornProofs.LessEq (Succ (Var 2)) (Var 0)]|_=>[] end))
   (length (recursive_rows k Var)).
Definition program := map clause instructions ++ EquationProgram.program.
Definition model V R m H := ArithmeticPositiveClosureSyntax.least
 (operator program (shift_term V) (shift_term R) (shift_term m)) H (Succ V).
Theorem build G V R m : derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ V))
  (model (shift_term V) (shift_term R) (shift_term m) (Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G
   (operator program (shift_term V) (shift_term R) (shift_term m)) (Succ V) (operator_bounded _ _ _ _)) as M.
 unfold ArithmeticPositiveActions.insert in M; rewrite ArithmeticRelativeHornActions.operator_rename in M;exact M.
Qed.
Print Assumptions build.
