(** The input shape is determined by the accepted raw worker row itself. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticRawReplacementProgram ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticQuantifierBlocks ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses
 ArithmeticFusedOuterPassSyntax ArithmeticFusedOuterPassViews ArithmeticBinaryConstructors ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedOuterPassShapes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedOuterPassSyntax.ArithmeticFusedOuterPassSyntax.
Inductive shape:=SortCase|VarCase|ProdCase|LamCase|AppCase.
Definition subject s a b:=match s with SortCase=>unary TSort a|VarCase=>unary TVar a|ProdCase=>binary TPi a b
 |LamCase=>binary TLam a b|AppCase=>binary TApp a b end.
Definition choose G S n E t x X (m:derives G (ArithmeticFusedOuterPassViews.raw_model S)) (r:derives G (raw S n E t x))
 (use:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall s a b,derives J (Eq (rename_term f t) (subject s a b))->derives J (rename_formula f X)):
 derives G X.
Proof.
 pose (W:=worker_bound (checker S));pose (R:=syntax_table (checker S));pose (T:=raw_table S);pose (d:=Succ (syntax_bound (checker S))).
 eapply (ArithmeticRawReplacementProgram.cases G ArithmeticRawReplacementProgram.Replace W R d T (Succ W) [n;E;t;x]);[|exact m|exact r].
 repeat first [split|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
 Local Ltac take G W R d T n E t x use shape rule k args b :=
  match goal with |- derives (?h::?C) _=>
  let mv:=constr:(ArithmeticSourceModelWitnesses.under_block k G W h) in
  eapply (use _ (fun i=>k+i) mv shape (Var 2) b);apply symmetry;
  exact (ArithmeticRelativeHornArguments.argument (h::C) rule R d T (Succ W)
  (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) args [n;E;t;x] 2 eq_refl (here C h)) end.
 - take G W R d T n E t x use SortCase ArithmeticRawReplacementProgram.sort_rule 3 [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] Zero.
 - take G W R d T n E t x use VarCase ArithmeticRawReplacementProgram.variable_rule 5 [Var 0;Var 1;unary TVar (Var 2);Var 4] Zero.
 - take G W R d T n E t x use ProdCase (ArithmeticRawReplacementProgram.binder_rule false) 7 [Var 0;Var 1;binary TPi (Var 2) (Var 3);binary TPi (Var 4) (Var 5)] (Var 3).
 - take G W R d T n E t x use LamCase (ArithmeticRawReplacementProgram.binder_rule true) 7 [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TLam (Var 4) (Var 5)] (Var 3).
 - take G W R d T n E t x use AppCase ArithmeticRawReplacementProgram.application_rule 6 [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] (Var 3).
Defined.
End ArithmeticFusedOuterPassShapes.
Print Assumptions ArithmeticFusedOuterPassShapes.choose.
