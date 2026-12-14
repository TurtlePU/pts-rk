From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk.ExplicitPTS Require Import ClosedTarget.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOperandEvents RadixOperandScalar.
From PTSrk.ExplicitPTS.research Require RadixArgumentHost.
Import ListNotations.
Set Implicit Arguments.
Module J:=RadixArgumentHost. Module H:=RadixOperandTokenHost. Module D:=RadixOperandCopy. Module Q:=RadixOperandShare.
Module P:=RadixOperandPorts. Module I:=RadixOperandInstall. Module E:=RadixOperandEventPorts. Module X:=RadixOperandScalarPorts.
Module M:=RadixOperandTokenMachine. Module O:=RadixOperandOwner. Module A:=RadixArgumentMachine. Module G:=RadixArgumentRead.
Module B:=RadixBackendRelocate.
Definition apply_all {A B:Set}(fs:list(A->B))(xs:list A):=flat_map(fun f=>map f xs)fs.
Lemma contains_app {A B:Set}(fs:list(A->B))(xs:list A) f x:In f fs->In x xs->In(f x)(apply_all fs xs).
Proof. intros F Y;apply in_flat_map;exists f;split;[exact F|now apply in_map]. Qed.
Local Infix "@" := apply_all (at level 37,left associativity).
Create HintDb enumeration.
#[local] Hint Resolve R.all_small B.finite_signature : enumeration.
Ltac select :=
 first[solve[eauto 1 with enumeration]|
 lazymatch goal with
 | |- In _ (?xs++ ?ys)=>first[apply in_or_app;left;select|apply in_or_app;right;select]
 | |- In _ (apply_all _ _)=>apply contains_app;[select|select]
 | |- In _ (_::_)=>first[left;reflexivity|right;select]
 end].
Definition bits:list (bool):=
 [true;false].
Lemma bits_all k:In k bits. Proof. destruct k;unfold bits;select. Qed.
#[local] Hint Resolve bits_all : enumeration.
Definition ops:list (ClosedTarget.op):=
 [prod_tag;lam_tag;app_tag].
Lemma ops_all k:In k ops. Proof. destruct k;unfold ops;select. Qed.
#[local] Hint Resolve ops_all : enumeration.
Definition orders:list (comparison):=
 [Eq;Lt;Gt].
Lemma orders_all k:In k orders. Proof. destruct k;unfold orders;select. Qed.
#[local] Hint Resolve orders_all : enumeration.
Definition degrees:list (T.degree):=
 [T.Zero;T.One;T.Two;T.Three;T.Four].
Lemma degrees_all k:In k degrees. Proof. destruct k;unfold degrees;select. Qed.
#[local] Hint Resolve degrees_all : enumeration.
Definition modes:list (RadixOperandForest.role):=
 [RadixOperandForest.File;RadixOperandForest.ProofTerm;RadixOperandForest.Statement;RadixOperandForest.Drop]++([RadixOperandForest.Take] @ bits).
Lemma modes_all k:In k modes. Proof. destruct k;unfold modes;select. Qed.
#[local] Hint Resolve modes_all : enumeration.
Definition pctrl:list (P.cmd):=
 [P.Erase;P.Resume;P.Stop;P.Nil]++([P.Visit] @ modes)++([P.Push] @ modes)++([P.Saved] @ bits).
Lemma pctrl_all k:In k pctrl. Proof. destruct k;unfold pctrl;select. Qed.
#[local] Hint Resolve pctrl_all : enumeration.
Definition alabel:list (I.label):=
 ([I.Old] @ B.labels)++([I.Op] @ pctrl).
Lemma alabel_all k:In k alabel. Proof. destruct k;unfold alabel;select. Qed.
#[local] Hint Resolve alabel_all : enumeration.
Definition copying:list (D.cmd):=
 [D.Clone;D.Pair]++([D.BitBack] @ bits)++([D.Frame] @ R.smalls @ degrees @ degrees).
Lemma copying_all k:In k copying. Proof. destruct k;unfold copying;select. Qed.
#[local] Hint Resolve copying_all : enumeration.
Definition adapters:list (Q.adapter):=
 [Q.Start]++([Q.Both] @ bits)++([Q.Saved] @ bits).
Lemma adapters_all k:In k adapters. Proof. destruct k;unfold adapters;select. Qed.
#[local] Hint Resolve adapters_all : enumeration.
Definition qlabels:list (Q.label):=
 ([Q.Old] @ alabel)++([Q.Copy] @ copying)++([Q.Local] @ adapters).
Lemma qlabels_all k:In k qlabels. Proof. destruct k;unfold qlabels;select. Qed.
#[local] Hint Resolve qlabels_all : enumeration.
Definition forms:list (form):=
 [Rank;Global]++([Index] @ bits)++([Operator] @ ops).
Lemma forms_all k:In k forms. Proof. destruct k;unfold forms;select. Qed.
#[local] Hint Resolve forms_all : enumeration.
Definition transforms:list (transform):=
 [Copy;Plus;Minus;Zero;Literal].
Lemma transforms_all k:In k transforms. Proof. destruct k;unfold transforms;select. Qed.
#[local] Hint Resolve transforms_all : enumeration.
Definition headers:list (header):=
 ([Head] @ bits @ bits @ transforms).
Lemma headers_all k:In k headers. Proof. destruct k;unfold headers;select. Qed.
#[local] Hint Resolve headers_all : enumeration.
Definition states:list (X.state):=
 ([X.State] @ forms @ orders @ bits @ bits @ bits @ bits).
Lemma states_all k:In k states. Proof. destruct k;unfold states;select. Qed.
#[local] Hint Resolve states_all : enumeration.
Definition arith:list (X.symbol):=
 [X.End]++([X.Bit] @ bits)++([X.Read] @ states)++([X.Take] @ states @ bits)++([X.Done] @ states)++([X.Frame] @ bits @ bits @ bits @ bits @ bits)++([X.Return] @ headers).
Lemma arith_all k:In k arith. Proof. destruct k;unfold arith;select. Qed.
#[local] Hint Resolve arith_all : enumeration.
Definition event_read:list (E.cmd):=
 [E.Scan;E.Resume;E.Next;E.Exit;E.EndEvents]++([E.Visit] @ bits)++([E.Right] @ bits @ bits)++([E.Row] @ forms)++([E.Shift] @ bits).
Lemma event_read_all k:In k event_read. Proof. destruct k;unfold event_read;select. Qed.
#[local] Hint Resolve event_read_all : enumeration.
Definition machine:list (M.cmd):=
 [M.Run;M.Emit;M.EndEvents;M.Cons;M.Nil;M.Adjusted;M.Continue;M.Clear]++([M.Row] @ forms)++([M.Shift] @ bits)++([M.Adjust] @ bits @ bits)++([M.Prepend] @ bits).
Lemma machine_all k:In k machine. Proof. destruct k;unfold machine;select. Qed.
#[local] Hint Resolve machine_all : enumeration.
Definition material:list (H.ctrl):=
 [H.Config;H.Collect;H.Start]++([H.Load] @ bits)++([H.Archive] @ bits).
Lemma material_all k:In k material. Proof. destruct k;unfold material;select. Qed.
#[local] Hint Resolve material_all : enumeration.
Definition inputs:list (H.label):=
 ([H.Core] @ qlabels)++([H.Visit] @ event_read)++([H.Num] @ arith)++([H.Eval] @ machine)++([H.New] @ material).
Lemma inputs_all k:In k inputs. Proof. destruct k;unfold inputs;select. Qed.
#[local] Hint Resolve inputs_all : enumeration.
Definition owner:list (O.cmd):=
 [O.Assign;O.Digits;O.Done]++([O.Tick] @ bits)++([O.Back] @ bits @ bits)++([O.Begin] @ R.smalls @ degrees)++([O.Frame] @ R.smalls @ degrees @ degrees)++([O.Owned] @ R.smalls @ degrees).
Lemma owner_all k:In k owner. Proof. destruct k;unfold owner;select. Qed.
#[local] Hint Resolve owner_all : enumeration.
Definition roles:list (A.role):=
 [A.File;A.ProofTerm;A.Skip].
Lemma roles_all k:In k roles. Proof. destruct k;unfold roles;select. Qed.
#[local] Hint Resolve roles_all : enumeration.
Definition atoms:list (A.atom):=
 [A.Sort;A.Global;A.Index].
Lemma atoms_all k:In k atoms. Proof. destruct k;unfold atoms;select. Qed.
#[local] Hint Resolve atoms_all : enumeration.
Definition optional:list (option ClosedTarget.op):=
 [None]++([@Some ClosedTarget.op] @ ops).
Lemma optional_all k:In k optional. Proof. destruct k;unfold optional;select. Qed.
#[local] Hint Resolve optional_all : enumeration.
Definition compilation:list (A.cmd):=
 [A.Wipe;A.Erase;A.Resume;A.Nil;A.Cons;A.Alias;A.App;A.Keep;A.BuildApp;A.Save;A.Owner;A.End;A.Result]++([A.Fetch] @ roles)++([A.Visit] @ roles)++([A.Take] @ ops)++([A.Pop2] @ optional)++([A.Build2] @ optional)++([A.Lit] @ atoms)++([A.Op] @ ops).
Lemma compilation_all k:In k compilation. Proof. destruct k;unfold compilation;select. Qed.
#[local] Hint Resolve compilation_all : enumeration.
Definition survey:list (G.cmd):=
 [G.Forest;G.Visit;G.Resume;G.Next;G.Rest;G.Copy;G.Copied;G.Attach;G.One;G.Advance;G.EndRows;G.Assoc;G.EndMap;G.Result]++([G.Both] @ bits)++([G.Inc] @ bits)++([G.Prepend] @ bits)++([G.Row] @ forms).
Lemma survey_all k:In k survey. Proof. destruct k;unfold survey;select. Qed.
#[local] Hint Resolve survey_all : enumeration.
Definition handoffs:list (J.ctrl):=
 [J.Start;J.Numbered;J.Split;J.Compiled;J.Check;J.Surveyed;J.Finish;J.First;J.Zero;J.Pair]++([J.Second] @ bits)++([J.Build] @ bits @ bits)++([J.Back] @ bits)++([J.Park] @ bits).
Lemma handoffs_all k:In k handoffs. Proof. destruct k;unfold handoffs;select. Qed.
#[local] Hint Resolve handoffs_all : enumeration.
Definition labels:list (J.label):=
 ([J.Core] @ inputs)++([J.Num] @ owner)++([J.Shape] @ compilation)++([J.Scan] @ survey)++([J.New] @ handoffs).
Lemma finite_signature k:In k labels. Proof. destruct k;unfold labels;select. Qed.
#[local] Hint Resolve finite_signature : enumeration.
Print Assumptions finite_signature.
