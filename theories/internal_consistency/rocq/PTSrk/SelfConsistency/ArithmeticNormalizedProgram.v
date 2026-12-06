(** Literal arithmetic clauses for the existing auxiliary normalized typing,
    weak readback and strong certificate relations. Original syntax operations
    are guarded references to a separate ORIGINAL checker model. No clause
    assumes typing soundness, normalization, or a successful worker history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
  ArithmeticCheckerProgram ArithmeticHornProofs ArithmeticRelativeHornSyntax.
Module ArithmeticNormalizedProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.
Inductive operation:=
| NShape
| AShape
| WShape
| WeakTarget
| ReadN
| ReadA
| Normal
| AtomicNormal
| Wf
| Typing
| CheckN
| CheckA
| CheckW.
(** Slots belong to a separate table. This reuses only the existing tuple
    encoding, not the meanings of the original checker opcodes. *)
Definition slot op:=match op with
|NShape=>Positive|AShape=>Natural|WShape=>Scope|WeakTarget=>Context
|ReadN=>Shift|ReadA=>Substitute|Normal=>Lookup|AtomicNormal=>Maximum
|Wf=>ArithmeticCheckerProgram.Rule|Typing=>Children|CheckN=>Tree|CheckA=>Binary|CheckW=>ProofQuery end.
Definition query op xs:=invoke (slot op) xs.
Definition make_rule h rec ext tests:=Rule
  {|head:=h;premises:=rec++ext;guards:=tests|} (length rec).
Definition n_atomic:=make_rule (query NShape [unary CVar (Var 0)]) [query AShape [Var 0]] [] [].
Definition n_lambda:=make_rule (query NShape [binary CAbstraction (Var 0) (Var 1)])
  [query NShape [Var 0];query NShape [Var 1]] [] [].
Definition n_expand:=make_rule (query NShape [binary CConversion (Var 0) (Var 1)])
  [query WShape [Var 0];query NShape [Var 1]] [] [].
Definition a_sort:=make_rule (query AShape [atom TSort]) [] [] [].
Definition a_variable:=make_rule (query AShape [atom TVar]) [] [] [].
Definition a_product:=make_rule (query AShape [binary TPi (Var 0) (Var 1)])
  [query NShape [Var 0];query NShape [Var 1]] [] [].
Definition a_application:=make_rule (query AShape [binary TApp (Var 0) (Var 1)])
  [query AShape [Var 0];query NShape [Var 1]] [] [].
Definition w_beta:=make_rule (query WShape [binary SContract (Var 0) (Var 1)])
  [query NShape [Var 0];query NShape [Var 1]] [] [].
Definition w_function:=make_rule (query WShape [unary SAppLeft (Var 0)]) [query WShape [Var 0]] [] [].

(** Weak target retains the discarded certificate syntax but does not require
    its strong acceptance. That distinction is the native readback definition. *)
Definition target_beta:=make_rule
  (query WeakTarget [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);
    binary SContract (Var 4) (Var 5);Var 6])
  [query NShape [Var 4];query NShape [Var 5]]
  [invoke Scope [Var 0;Var 1];invoke Scope [Succ (Var 0);Var 2];invoke Scope [Var 0;Var 3];
   invoke Substitute [Zero;Var 3;Var 2;Var 6];invoke Scope [Var 0;Var 6]] [].
Definition target_function:=make_rule
  (query WeakTarget [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)])
  [query WeakTarget [Var 0;Var 1;Var 3;Var 4]] [invoke Scope [Var 0;Var 2]] [].
Definition read_atomic:=make_rule (query ReadN [Var 0;Var 1;unary CVar (Var 2);Var 3])
  [query ReadA [Var 0;Var 1;Var 2;Var 3]] [] [].
Definition read_lambda:=make_rule (query ReadN [Var 0;binary TLam (Var 1) (Var 2);
  binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)])
  [query ReadN [Var 0;Var 1;Var 3;Var 5];query ReadN [Succ (Var 0);Var 2;Var 4;Var 6]] [] [].
Definition read_expand:=make_rule (query ReadN [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4])
  [query WeakTarget [Var 0;Var 1;Var 2;Var 5];query ReadN [Var 0;Var 5;Var 3;Var 4]] [] [].
Definition read_sort:=make_rule (query ReadA [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)])
  [] [invoke Scope [Var 0;unary TSort (Var 1)]] [].
Definition read_variable:=make_rule (query ReadA [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)])
  [] [invoke Scope [Var 0;unary TVar (Var 1)]] [].
Definition read_product:=make_rule (query ReadA [Var 0;binary TPi (Var 1) (Var 2);
  binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)])
  [query ReadN [Var 0;Var 1;Var 3;Var 5];query ReadN [Succ (Var 0);Var 2;Var 4;Var 6]] [] [].
Definition read_application:=make_rule (query ReadA [Var 0;binary TApp (Var 1) (Var 2);
  binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)])
  [query ReadA [Var 0;Var 1;Var 3;Var 5];query ReadN [Var 0;Var 2;Var 4;Var 6]] [] [].

Definition normal_atomic:=make_rule (query Normal [Var 0;Var 1]) [query AtomicNormal [Var 0;Var 1]] [] [].
Definition normal_lambda:=make_rule (query Normal [Var 0;binary TLam (Var 1) (Var 2)])
  [query Normal [Var 0;Var 1];query Normal [Succ (Var 0);Var 2]] [] [].
Definition normal_sort:=make_rule (query AtomicNormal [Var 0;unary TSort (Var 1)])
  [] [invoke Scope [Var 0;unary TSort (Var 1)]] [].
Definition normal_variable:=make_rule (query AtomicNormal [Var 0;unary TVar (Var 1)])
  [] [invoke Scope [Var 0;unary TVar (Var 1)]] [].
Definition normal_product:=make_rule (query AtomicNormal [Var 0;binary TPi (Var 1) (Var 2)])
  [query Normal [Var 0;Var 1];query Normal [Succ (Var 0);Var 2]] [] [].
Definition normal_application:=make_rule (query AtomicNormal [Var 0;binary TApp (Var 1) (Var 2)])
  [query AtomicNormal [Var 0;Var 1];query Normal [Var 0;Var 2]] [] [].

Definition wf_empty:=make_rule (query Wf [Zero;atom GEmpty]) [] [] [].
Definition wf_extend:=make_rule (query Wf [Succ (Var 0);binary GExtend (Var 1) (Var 2)])
  [query Typing [Var 0;Var 1;Var 2;unary TSort (Var 3)];query Normal [Var 0;Var 2]]
  [invoke Natural [Var 3;Var 4]] [].
Definition typing_sort:=make_rule (query Typing [Var 0;Var 1;unary TSort (Var 2);unary TSort (nc 0)])
  [query Wf [Var 0;Var 1]] [invoke Natural [Var 2;Var 3]] [].
Definition typing_variable:=make_rule (query Typing [Var 0;Var 1;unary TVar (Var 2);Var 4])
  [query Wf [Var 0;Var 1]] [invoke Natural [Var 2;Var 3];invoke Lookup [Var 1;Var 3;Var 4]]
  [LessEq (Succ (Var 3)) (Var 0)].
Definition typing_product:=make_rule (query Typing [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)])
  [query Typing [Var 0;Var 1;Var 2;unary TSort (Var 6)];query ReadN [Var 0;Var 2;Var 5;Var 4];
   query Typing [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;unary TSort (Var 8)]]
  [invoke Natural [Var 6;Var 7];invoke Natural [Var 8;Var 9];invoke Natural [Var 10;Var 11];
   invoke Maximum [Succ (Var 7);Var 9;Var 11]] [].
Definition typing_lambda:=make_rule (query Typing [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)])
  [query Typing [Var 0;Var 1;Var 2;unary TSort (Var 7)];query ReadN [Var 0;Var 2;Var 6;Var 4];
   query Typing [Var 0;Var 1;Var 4;unary TSort (Var 7)];
   query Typing [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 5;unary TSort (Var 9)];
   query Normal [Succ (Var 0);Var 5];query Typing [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;Var 5]]
  [invoke Natural [Var 7;Var 8];invoke Natural [Var 9;Var 10]] [].
Definition typing_application:=make_rule (query Typing [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6])
  [query Typing [Var 0;Var 1;Var 2;binary TPi (Var 4) (Var 5)];query Typing [Var 0;Var 1;Var 3;Var 4];
   query Typing [Var 0;Var 1;Var 8;Var 4];query Typing [Var 0;Var 1;Var 4;unary TSort (Var 9)];
   query Typing [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 5;unary TSort (Var 11)];
   query Typing [Var 0;Var 1;Var 6;unary TSort (Var 11)];query Normal [Var 0;Var 6];
   query ReadN [Var 0;Var 3;Var 7;Var 8];query ReadN [Var 0;Var 14;Var 13;Var 6]]
  [invoke Natural [Var 9;Var 10];invoke Natural [Var 11;Var 12];invoke Substitute [Zero;Var 8;Var 5;Var 14]] [].

Definition check_atomic:=make_rule (query CheckN [Var 0;Var 1;unary CVar (Var 2)])
  [query CheckA [Var 0;Var 1;Var 2]] [] [].
Definition check_lambda:=make_rule (query CheckN [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4)])
  [query CheckN [Var 0;Var 1;Var 3];query CheckN [Succ (Var 0);Var 2;Var 4]] [] [].
Definition check_expand:=make_rule (query CheckN [Var 0;Var 1;binary CConversion (Var 2) (Var 3)])
  [query WeakTarget [Var 0;Var 1;Var 2;Var 4];query CheckW [Var 0;Var 1;Var 2];query CheckN [Var 0;Var 4;Var 3]] [] [].
Definition check_sort:=make_rule (query CheckA [Var 0;unary TSort (Var 1);atom TSort])
  [] [invoke Scope [Var 0;unary TSort (Var 1)]] [].
Definition check_variable:=make_rule (query CheckA [Var 0;unary TVar (Var 1);atom TVar])
  [] [invoke Scope [Var 0;unary TVar (Var 1)]] [].
Definition check_product:=make_rule (query CheckA [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4)])
  [query CheckN [Var 0;Var 1;Var 3];query CheckN [Succ (Var 0);Var 2;Var 4]] [] [].
Definition check_application:=make_rule (query CheckA [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4)])
  [query CheckA [Var 0;Var 1;Var 3];query CheckN [Var 0;Var 2;Var 4]] [] [].
Definition check_beta:=make_rule (query CheckW [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5)])
  [query CheckN [Var 0;Var 1;Var 4];query CheckN [Var 0;Var 3;Var 5]]
  [invoke Scope [Succ (Var 0);Var 2]] [].
Definition check_function:=make_rule (query CheckW [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3)])
  [query CheckW [Var 0;Var 1;Var 3]] [invoke Scope [Var 0;Var 2]] [].
Definition selected op:=match op with
|NShape=>[n_atomic;n_lambda;n_expand]|AShape=>[a_sort;a_variable;a_product;a_application]
|WShape=>[w_beta;w_function]|WeakTarget=>[target_beta;target_function]
|ReadN=>[read_atomic;read_lambda;read_expand]|ReadA=>[read_sort;read_variable;read_product;read_application]
|Normal=>[normal_atomic;normal_lambda]|AtomicNormal=>[normal_sort;normal_variable;normal_product;normal_application]
|Wf=>[wf_empty;wf_extend]|Typing=>[typing_sort;typing_variable;typing_product;typing_lambda;typing_application]
|CheckN=>[check_atomic;check_lambda;check_expand]|CheckA=>[check_sort;check_variable;check_product;check_application]
|CheckW=>[check_beta;check_function] end.
Definition all_operations:=[NShape;AShape;WShape;WeakTarget;ReadN;ReadA;Normal;AtomicNormal;Wf;Typing;CheckN;CheckA;CheckW].
Definition program:=concat (map selected all_operations).
Lemma program_count : length program=40.
Proof. reflexivity. Qed.
End ArithmeticNormalizedProgram.
Print Assumptions ArithmeticNormalizedProgram.program_count.
