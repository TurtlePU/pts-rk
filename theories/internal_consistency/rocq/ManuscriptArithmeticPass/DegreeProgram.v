(** Finite object-arithmetic program. Pass first evaluates the children.
    Link inspects those outputs and adds the root contraction flag. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction
  ArithmeticFiniteLeastRelation ArithmeticFiniteComprehension ArithmeticFiniteSetActions
  ArithmeticPositiveClosureSyntax ArithmeticPositiveActions ArithmeticClauseRenaming ArithmeticCallSyntax.
From ManuscriptArithmeticDecoration Require SubjectTags.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.
Local Abbreviation env := (nat -> term).
Inductive shape := universe | index | pi | lambda | app.
Definition shapes := [universe;index;pi;lambda;app].
Definition form q x y := match q with
  | universe => unary TSort x | index => unary TVar x | pi => binary TPi x y
  | lambda => binary TLam x y | app => binary TApp x y end.
Definition except q := filter (fun p => negb (match p,q with
  | universe,universe | index,index | pi,pi | lambda,lambda | app,app=>true | _,_=>false end)) shapes.
Inductive outcome := below | hit | above.
Inductive instruction :=
| frozen (q : shape)
| mismatch (data label : shape)
| body_pass | children_pass
| rigid (q : shape) | unmarked (q : shape)
| bad_tag (q : shape) | bad_left (q : shape) | bad_right (q : shape)
| compare (k : outcome).

Definition instructions := map frozen [universe;index;pi] ++
  flat_map (fun q=>map (mismatch q) (except q)) [lambda;app] ++ [body_pass;children_pass] ++
  map rigid (except lambda) ++ map unmarked (except lambda) ++ map bad_tag (except app) ++
  map bad_left (except universe) ++ map bad_right (except universe) ++
  map compare [below;hit;above].

Definition pass_args (d s h x y c : term) := [d;s;h;x;y;c].
Definition link_args (d s h u v x y c : term) := [d;s;h;u;v;x;y;c].
Definition stay d s h u v := link_args d s h u v (binary TApp s u) (binary TApp h v) Zero.
Definition project (a : env) k := match k with
| frozen q => let s:=form q (a 1) (a 2) in pass_args (a 0) s (a 3) s (a 3) Zero
| mismatch q p => let s:=form q (a 1) (a 2) in let h:=form p (a 3) (a 4) in
                  pass_args (a 0) s h s h Zero
| body_pass => pass_args (a 0) (binary TLam (a 1) (a 2)) (binary TLam (a 3) (a 4))
                      (binary TLam (a 1) (a 5)) (binary TLam (a 3) (a 6)) (a 7)
| children_pass => pass_args (a 0) (binary TApp (a 1) (a 2)) (binary TApp (a 3) (a 4))
                      (a 11) (a 12) (Add (a 13) (Add (a 10) (a 7)))
| rigid q => stay (a 0) (form q (a 1) (a 2)) (a 3) (a 4) (a 5)
| unmarked q => stay (a 0) (binary TLam (a 1) (a 2)) (form q (a 3) (a 4)) (a 5) (a 6)
| bad_tag q => stay (a 0) (binary TLam (a 1) (a 2))
                 (binary TLam (form q (a 3) (a 4)) (a 5)) (a 6) (a 7)
| bad_left q => stay (a 0) (binary TLam (a 1) (a 2))
                 (binary TLam (binary TApp (form q (a 3) (a 4)) (a 5)) (a 6)) (a 7) (a 8)
| bad_right q => stay (a 0) (binary TLam (a 1) (a 2))
                 (binary TLam (binary TApp (unary TSort (a 3)) (form q (a 4) (a 5))) (a 6)) (a 7) (a 8)
| compare k =>
    let s:=binary TLam (a 1) (a 2) in let h:=binary TLam (SubjectTags.grades (a 3) (a 4)) (a 5) in
    match k with hit=>link_args (a 0) s h (a 6) (a 7) (a 11) (a 12) (Succ Zero)
               | _=>stay (a 0) s h (a 6) (a 7) end
end.
Definition operation k := match k with frozen _ | mismatch _ _ | body_pass | children_pass => Tree | _ => Children end.
Definition inner k (a : env) : list (opcode*list term) := match k with
| body_pass => [(Tree,pass_args (a 0) (a 2) (a 4) (a 5) (a 6) (a 7))]
| children_pass => [(Tree,pass_args (a 0) (a 1) (a 3) (a 5) (a 6) (a 7));
                    (Tree,pass_args (a 0) (a 2) (a 4) (a 8) (a 9) (a 10));
                    (Children,link_args (a 0) (a 5) (a 6) (a 8) (a 9) (a 11) (a 12) (a 13))]
| _=>[] end.
Definition original k (a : env) : list (opcode*list term) := match k with
| compare branch =>
    [(Natural,[a 3;a 8]);(Natural,[a 4;a 9]);(Maximum,[Succ (a 8);a 9;a 10])] ++
    match branch with hit=>[(Substitute,[Zero;a 6;a 2;a 11]);(Substitute,[Zero;a 7;a 5;a 12])]|_=>[] end
| _=>[] end.
Definition tests k (a : env) := match k with
| compare below => [LessEq (Succ (a 10)) (a 0)] | compare hit=>[Equal (a 10) (a 0)]
| compare above=>[LessEq (Succ (a 0)) (a 10)] | _=>[] end.
Definition call (q : opcode*list term) := invoke (fst q) (snd q).
Definition rule k := Rule (make (operation k) (project Var k)
  (map call (inner k Var) ++ map call (original k Var)) (tests k Var)) (length (inner k Var)).
Definition program := map rule instructions.
Definition table V W U H := ArithmeticPositiveClosureSyntax.least
  (operator program (shift_term V) (shift_term U) (shift_term (Succ W))) H (Succ V).
Definition seen V H q := fact H (Succ V) (fst q) (snd q).
Definition pass V H d s h x y c := fact H (Succ V) Tree (pass_args d s h x y c).
Definition link V H d s h u v x y c := fact H (Succ V) Children (link_args d s h u v x y c).
Definition exists_table G V W U : derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ V))
   (table (shift_term V) (shift_term W) (shift_term U) (Var 0))).
Proof.
  pose proof (ArithmeticFiniteLeastRelation.construct_least G
     (operator program (shift_term V) (shift_term U) (shift_term (Succ W))) (Succ V)
     (operator_bounded _ _ _ _)) as H.
  unfold ArithmeticPositiveActions.insert in H; rewrite ArithmeticRelativeHornActions.operator_rename in H; exact H.
Qed.
Lemma tag_formats a b : SubjectTags.grades a b = binary TApp (unary TSort a) (unary TSort b).
Proof. reflexivity. Qed.
Example program_size : length program = 36.
Proof. reflexivity. Qed.
