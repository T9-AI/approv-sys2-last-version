(function(){
  function setupCanvas(canvas, outputInput, onDraw){
    if(!canvas) return { clear: function(){} };

    const ctx = canvas.getContext("2d");
    let drawing = false;
    let lastX = 0, lastY = 0;

    function resizeForHiDPI(){
      const rect = canvas.getBoundingClientRect();
      const dpr = window.devicePixelRatio || 1;
      canvas.width = Math.round(rect.width * dpr);
      canvas.height = Math.round(rect.height * dpr);
      ctx.setTransform(dpr,0,0,dpr,0,0);
      ctx.lineWidth = 2.2;
      ctx.lineCap = "round";
      ctx.lineJoin = "round";
      ctx.strokeStyle = "#111827";
    }

    function getPos(e){
      const rect = canvas.getBoundingClientRect();
      const t = (e.touches && e.touches[0]) ? e.touches[0] : null;
      const clientX = t ? t.clientX : e.clientX;
      const clientY = t ? t.clientY : e.clientY;
      return {
        x: clientX - rect.left,
        y: clientY - rect.top
      };
    }

    function start(e){
      e.preventDefault();
      drawing = true;
      const p = getPos(e);
      lastX = p.x; lastY = p.y;
      if(onDraw) onDraw();
    }
    function move(e){
      if(!drawing) return;
      e.preventDefault();
      const p = getPos(e);
      ctx.beginPath();
      ctx.moveTo(lastX, lastY);
      ctx.lineTo(p.x, p.y);
      ctx.stroke();
      lastX = p.x; lastY = p.y;

      if(outputInput){
        try{
          outputInput.value = canvas.toDataURL("image/png");
        }catch(_){}
      }
    }
    function end(e){
      if(!drawing) return;
      e.preventDefault();
      drawing = false;
      if(outputInput){
        try{ outputInput.value = canvas.toDataURL("image/png"); }catch(_){}
      }
    }

    function clear(){
      const rect = canvas.getBoundingClientRect();
      ctx.clearRect(0,0,rect.width,rect.height);
      if(outputInput) outputInput.value = "";
    }

    resizeForHiDPI();
    window.addEventListener("resize", resizeForHiDPI);

    canvas.addEventListener("mousedown", start);
    canvas.addEventListener("mousemove", move);
    canvas.addEventListener("mouseup", end);
    canvas.addEventListener("mouseleave", end);

    canvas.addEventListener("touchstart", start, {passive:false});
    canvas.addEventListener("touchmove", move, {passive:false});
    canvas.addEventListener("touchend", end, {passive:false});

    return { clear };
  }

  function setupWidget(root){
    const canvas = root.querySelector("[data-sig-canvas='1']");
    const out = root.querySelector("[data-sig-output='1']");
    const clearBtn = root.querySelector("[data-sig-clear='1']");
    const uploadInput = root.querySelector("[data-sig-upload='1']");
    const uploadPreview = root.querySelector("[data-sig-upload-preview='1']");
    const useSaved = root.querySelector("input[name='use_saved_signature']");
    const tabs = Array.from(root.querySelectorAll("[data-sig-tab]"));
    const panes = Array.from(root.querySelectorAll("[data-sig-pane]"));

    function setTab(name){
      tabs.forEach((btn) => {
        const active = btn.dataset.sigTab === name;
        btn.classList.toggle("is-active", active);
      });
      panes.forEach((pane) => {
        const show = pane.dataset.sigPane === name;
        if(show){
          pane.removeAttribute("hidden");
        } else {
          pane.setAttribute("hidden", "hidden");
        }
      });
    }

    function clearUploadPreview(){
      if(uploadPreview){
        uploadPreview.innerHTML = "<span class=\"muted small\">No image selected.</span>";
      }
    }

    const canvasApi = setupCanvas(canvas, out, () => {
      if(useSaved) useSaved.checked = false;
      if(uploadInput){
        uploadInput.value = "";
        clearUploadPreview();
      }
    });

    if(clearBtn){
      clearBtn.addEventListener("click", () => {
        canvasApi.clear();
        if(uploadInput){
          uploadInput.value = "";
          clearUploadPreview();
        }
      });
    }

    if(uploadInput){
      uploadInput.addEventListener("change", () => {
        if(useSaved) useSaved.checked = false;
        if(out) out.value = "";
        canvasApi.clear();
        const file = uploadInput.files && uploadInput.files[0];
        if(!file){
          clearUploadPreview();
          return;
        }
        const reader = new FileReader();
        reader.onload = function(evt){
          if(uploadPreview){
            const img = document.createElement("img");
            img.src = evt.target.result;
            uploadPreview.innerHTML = "";
            uploadPreview.appendChild(img);
          }
        };
        reader.readAsDataURL(file);
      });
    }

    if(useSaved){
      useSaved.addEventListener("change", () => {
        if(useSaved.checked){
          if(out) out.value = "";
          if(uploadInput){
            uploadInput.value = "";
            clearUploadPreview();
          }
          canvasApi.clear();
        }
      });
    }

    tabs.forEach((btn) => {
      btn.addEventListener("click", () => {
        setTab(btn.dataset.sigTab || "draw");
      });
    });

    if(tabs.length){
      setTab(tabs[0].dataset.sigTab || "draw");
    }
  }

  document.addEventListener("DOMContentLoaded", function(){
    const widgets = document.querySelectorAll("[data-sig-widget='1']");
    if(widgets.length){
      widgets.forEach(setupWidget);
      return;
    }

    const fallback = document.querySelector("[data-sig-canvas='1']");
    if(fallback){
      setupCanvas(
        fallback,
        document.querySelector("[data-sig-output='1']"),
        () => {
          const chk = document.querySelector("input[name='use_saved_signature']");
          if(chk) chk.checked = false;
        }
      );
    }
  });
})();
