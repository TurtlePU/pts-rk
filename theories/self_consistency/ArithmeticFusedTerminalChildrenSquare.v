(** The dependent readback result for the actual returned neutral function.
    All three outer replacements are the recorded compact rows of that call.
    The body row is recovered from its function slot's declaration. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticFusedFutureFrameEntries
 ArithmeticFusedCapturedIndexCall ArithmeticFusedCapturedCall ArithmeticFusedCapturedNumerics ArithmeticFusedTerminalChildren
 ArithmeticFusedTerminalCodomain.
Module ArithmeticFusedTerminalChildrenSquare.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation var a:=(unary TVar a).
Local Abbreviation pi A B:=(binary TPi A B).
Local Abbreviation app f u:=(binary TApp f u).
Local Abbreviation rn:=rename_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Definition result G s v O S0 mode q k C E a u A B b Ctype raw cert du quoted witness F X Z U V
 (call:derives G (ArithmeticFusedCapturedIndexCall.inputs mode witness O S0 s v q k C E (app (var a) u) Ctype))
 (old:derives G (ArithmeticFusedTerminalCodomain.premises O k C (var a) u A B b Ctype raw cert du quoted))
 (rf:derives G (replaced (K s) Zero (depth v) E (var a) F))
 (tf:derives G (typing (interpretation s) (depth v) (context v) F (pi X Z)))
 (ru:derives G (replaced (K s) Zero (depth v) E u U))
 (rc:derives G (replaced (K s) Zero (depth v) E Ctype V)):
 derives G (ArithmeticFusedTerminalCodomain.result (target s) (depth v) U Z V).
Proof.
 pose proof (ArithmeticFusedTerminalChildren.from_call G O S0 s v mode witness q k C E (app (var a) u) Ctype
   a (pi A B) F (pi X Z) call (and_left _ _ _ old) rf tf) as rp.
 assert (st:derives G (start s v)) by (field call).
 assert (row:derives G (ArithmeticFusedTerminalCodomain.row mode O k C (var a) u A B b Ctype raw cert du quoted witness))
 by (apply and_intro;[field call|exact old]).
 eapply (ArithmeticFusedTerminalChildren.product G (K s) Zero (depth v) E A B X Z _
   (ArithmeticFusedCapturedNumerics.worker_conditions G s v st) rp);intros H g mv Y sh kids.
 pose proof (mv _ call) as ch;rewrite ArithmeticFusedCapturedIndexCall.inputs_ren,ArithmeticBinaryConstructors.binary_rename,
   ArithmeticArgumentPruning.unary_rename in ch.
 pose proof (mv _ row) as ro;rewrite ArithmeticFusedTerminalCodomain.row_ren,ArithmeticArgumentPruning.unary_rename in ro.
 pose proof (mv _ ru) as ur;pose proof (mv _ rc) as cr;rewrite replaced_rename in ur,cr.
 rewrite ArithmeticFusedTerminalCodomain.result_ren,target_ren.
 exact (ArithmeticFusedTerminalCodomain.from_call H (move_setup g s) (move_frame g v) (rename_parameters g O)
   (ArithmeticTypingOffsetParameters.rename_parameters g S0) mode (rn g q) (rn g k) (rn g C) (rn g E) Y
   (var (rn g a)) (rn g u) (rn g A) (rn g B) (rn g b) (rn g Ctype) (rn g raw) (rn g cert) (rn g du)
   (rn g quoted) (rn g witness) (rn g Z) (rn g U) (rn g V) ch (and_right _ _ _ ro) sh (and_right _ _ _ kids) ur cr).
Defined.
End ArithmeticFusedTerminalChildrenSquare.
Print Assumptions ArithmeticFusedTerminalChildrenSquare.result.
