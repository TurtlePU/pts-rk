(** The serialized raw equations carried by six-rule conversions. Both
    endpoints are outputs. Transitivity uses one literal shared midpoint.
    Scope and beta substitution are read from the original checker table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation
 ArithmeticFiniteSetActions ArithmeticPositiveActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.
Local Abbreviation env := (nat -> term).
Inductive parent := pi | lambda | app.
Inductive instruction := contract | left (p:parent) | right (p:parent) | refl | reduce | sym | trans.
Definition instructions := [contract;left pi;right pi;left lambda;right lambda;left app;right app;refl;reduce;sym;trans].
Definition operation k := match k with contract|left _|right _=>Context | _=>Tree end.
Definition parent_tag p := match p with pi=>TPi|lambda=>TLam|app=>TApp end.
Definition left_tag p := match p with pi=>SPiLeft|lambda=>SLamLeft|app=>SAppLeft end.
Definition right_tag p := match p with pi=>SPiRight|lambda=>SLamRight|app=>SAppRight end.
Definition inside p n := match p with app=>n|_=>Succ n end.
Definition fields k (v:env) := let n:=v 0 in match k with
 | contract => let A:=v 1 in let b:=v 2 in let u:=v 3 in
    [n;unary SContract (pair_term A (pair_term b u));binary TApp (binary TLam A b) u;v 4]
 | left p => let e:=v 1 in let t:=v 2 in let u:=v 3 in let B:=v 4 in
    [n;binary (left_tag p) e B;binary (parent_tag p) t B;binary (parent_tag p) u B]
 | right p => let A:=v 1 in let e:=v 2 in let t:=v 3 in let u:=v 4 in
    [n;binary (right_tag p) A e;binary (parent_tag p) A t;binary (parent_tag p) A u]
 | refl => [n;unary ERefl (v 1);v 1;v 1]
 | reduce => [n;unary EReduce (v 1);v 2;v 3]
 | sym => [n;unary ESym (v 1);v 3;v 2]
 | trans => [n;binary ETrans (v 1) (v 2);v 3;v 5]
 end.
Definition child k (v:env) : list (opcode*list term) := match k with
 | contract|refl=>[]
 | left _=>[(Context,[v 0;v 1;v 2;v 3])]
 | right p=>[(Context,[inside p (v 0);v 2;v 3;v 4])]
 | reduce=>[(Context,[v 0;v 1;v 2;v 3])]
 | sym=>[(Tree,[v 0;v 1;v 2;v 3])]
 | trans=>[(Tree,[v 0;v 1;v 3;v 4]);(Tree,[v 0;v 2;v 4;v 5])]
 end.
Definition syntax k (v:env) : list (opcode*list term) := match k with
 | contract=>[(Scope,[v 0;v 1]);(Scope,[Succ (v 0);v 2]);(Scope,[v 0;v 3]);
              (Substitute,[Zero;v 3;v 2;v 4])]
 | left p=>[(Scope,[inside p (v 0);v 4])] | right _=>[(Scope,[v 0;v 1])]
 | refl=>[(Scope,[v 0;v 1])] | _=>[] end.
Definition request (q : opcode*list term) := invoke (fst q) (snd q).
Definition clause k := Rule (make (operation k) (fields k Var)
 (map request (child k Var) ++ map request (syntax k Var)) []) (length (child k Var)).
Definition program := map clause instructions.
Definition model V R m H := ArithmeticPositiveClosureSyntax.least
 (operator program (shift_term V) (shift_term R) (shift_term m)) H (Succ V).
Definition build_table G V R m :
 derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ V))
   (model (shift_term V) (shift_term R) (shift_term m) (Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G
    (operator program (shift_term V) (shift_term R) (shift_term m)) (Succ V)
    (operator_bounded _ _ _ _)) as M.
 unfold ArithmeticPositiveActions.insert in M; rewrite ArithmeticRelativeHornActions.operator_rename in M; exact M.
Defined.
Print Assumptions build_table.
