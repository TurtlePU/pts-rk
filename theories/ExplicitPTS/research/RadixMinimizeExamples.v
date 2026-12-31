From Stdlib Require Import Lists.List.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixMinimize.
Import ListNotations.

(** Pure computation with no extraction. [Left] and [Right] recur
    through different labels. They and the two readers can be merged.
    [Broken] loses a rule, and [Later] only reveals that difference
    after another pass. The two answers are inert public symbols. *)
Inductive label : Set :=
  Left | Right | Broken | Later | Yes | No | Read | Again | Stop.
Definition eq_label (x y : label) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition labels := [Left; Right; Broken; Later; Yes; No; Read; Again; Stop].
Definition pos x := match x with Read | Again | Stop => false | _ => true end.
Definition send s : graph@{Set Set Set Set} label nat := equation (node s []) (node Stop []).
Definition rules p n :=
  match p, n with
  | Left, (Read | Again) => Some (send Left)
  | Right, (Read | Again) => Some (send Right)
  | Later, (Read | Again) => Some (send Broken)
  | (Left | Right | Broken | Later), Stop => Some empty
  | _, _ => None
  end.
Definition colour := minimize eq_label labels pos (fun _ => 0) rules [Yes; No].
Example classes :
  map colour labels = [Left; Left; Broken; Later; Yes; No; Read; Read; Stop].
Proof. vm_compute; reflexivity. Qed.

(** A change to a wire endpoint must prevent merging even when the same
    labels occur on both sides. *)
Definition wires (x y : nat) : graph@{Set Set Set Set} label nat :=
  equation (node Yes [var x]) (node No [var y]).
Definition cross p n :=
  match p, n with
  | Left, Read => Some (wires 0 1)
  | Right, Read => Some (wires 1 0)
  | _, _ => None
  end.
Definition degree x := match x with Left | Right | Later | Yes | No | Read => 1 | _ => 0 end.
Definition route := minimize eq_label labels pos degree cross [Yes; No].
Example preserve_wiring : route Left <> route Right.
Proof. vm_compute; discriminate. Qed.
Example preserve_arity : route Broken <> route Later.
Proof. vm_compute; discriminate. Qed.
